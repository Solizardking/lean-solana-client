# Phase 5 (first slice): vote transaction encoding in pure Lean

*Built Nov 28, 2026. This slice is the encoding layer only: a byte-exact
`UpdateVoteState` serializer and a signed legacy vote transaction builder,
plus the design for everything that must exist before this client may
honestly cast a vote. No replay, no Tower, no transaction sent to any
cluster, no keypairs generated.*

Everything below is compiled by `lsc` and checked against expected bytes
constructed independently in Python (`scripts/gen_vote_expected.py`), the
same pattern as the gossip vectors. Every Agave layout claim in this doc
was read from Agave source during this session (docs.rs source views; the
exact files are cited inline and listed at the end) — including two places
where the original design brief for this slice was wrong and the source
won. Those corrections are flagged where they occur.

## What shipped

| Piece | Where | Notes |
|---|---|---|
| Vote payload serializer | `prog/solana/vote.lean` (`SolVote.updateData`) | `VoteStateUpdate` bincode: discriminant, lockouts, root option, hash, timestamp option; returns length |
| Switch variant | `SolVote.updateDataSwitch` | discriminant 9, same fields, trailing 32-byte switch proof hash. Serialized but not yet exercised by a vector |
| Signed vote transaction | `SolVote.voteTx` | legacy tx in `SolTx.transfer`'s exact construction style: `[1][sig 64][msg]`, header (1, 0, 1), 3 keys (authority, vote account, vote program), 1 instruction (prog 2, accts [1, 0]); data length is shortvec, so a full 31-lockout tower (434-byte payload) encodes correctly |
| Lockout input format | `SolVote.wrLocks` | lockouts are read from caller memory as 16-byte records (slot u64, confirmation_count u64; low 32 bits written) — the shape a future Tower will produce |
| Vectors | `tests/solana/vectors.lean`, `tests/solana/expected.lean` | expected bytes built field-by-field in `scripts/gen_vote_expected.py`; the authority pubkey there is derived by a pure-Python ed25519 that self-checks against RFC 8032 TEST 1 |
| Test runner | `tests/run_vote.sh` | builds `out/vote_vectors`, expects 3/3 |

Measured result (this session):

```
PASS upd-bytes
PASS upd-none
PASS vote-tx
PASS vote vectors (3/3)
```

- `upd-bytes`: lockouts [(100, 1), (101, 2)], root Some(99), hash 0xAA·32,
  no timestamp → 78 bytes, byte-exact.
- `upd-none`: lockout [(7, 31)], root None, hash 0·32, timestamp
  Some(1700000000) → 66 bytes, byte-exact.
- `vote-tx`: the first vector as a complete signed transaction → 281 bytes;
  the 216-byte message is byte-exact against the independent construction;
  the derived authority key equals the independently derived key; the
  signature verifies with the repo's own `Ed.verify`; a one-bit-tampered
  signature is rejected.

## The vote transaction spec (source-pinned)

### Instruction data: `VoteInstruction::UpdateVoteState`

Agave builds vote instructions with `Instruction::new_with_bincode`
(solana-program `src/vote/instruction.rs`), so the payload is bincode of
the `VoteInstruction` enum. Variant order in that enum — i.e. the u32 LE
discriminants — is:

| disc | variant | disc | variant |
|---|---|---|---|
| 0 | InitializeAccount(VoteInit) | 7 | AuthorizeChecked |
| 1 | Authorize | 8 | **UpdateVoteState(VoteStateUpdate)** |
| 2 | Vote(Vote) | 9 | **UpdateVoteStateSwitch(VoteStateUpdate, Hash)** |
| 3 | Withdraw(u64) | 10 | AuthorizeWithSeed |
| 4 | UpdateValidatorIdentity | 11 | AuthorizeCheckedWithSeed |
| 5 | UpdateCommission(u8) | 12 | CompactUpdateVoteState |
| 6 | VoteSwitch(Vote, Hash) | 13 | CompactUpdateVoteStateSwitch |

(Verified identical in solana-program 1.18.4's mirror and 2.1.2; newer
crates append TowerSync variants at 14/15, which this client does not use.
The compact variants at 12/13 use a short_vec-based compressed lockout
encoding; they are deliberately out of scope for this slice.)

`VoteStateUpdate` (solana-program 1.18.4 `src/vote/state/mod.rs`; the
current solana-vote-interface `state/mod.rs` agrees field for field):

```rust
pub struct VoteStateUpdate {
    pub lockouts: VecDeque<Lockout>,
    pub root: Option<Slot>,
    pub hash: Hash,
    pub timestamp: Option<UnixTimestamp>,
}
pub struct Lockout { pub slot: Slot /* u64 */, pub confirmation_count: u32 }
```

Bincode layout, in order: u32 LE discriminant (8 or 9) · u64 LE lockout
count · per lockout: u64 LE slot, u32 LE confirmation_count · root:
1 byte (0 = None, 1 = Some) + u64 LE slot if Some · hash: 32 raw bytes ·
timestamp: 1 byte + i64 LE if Some. For UpdateVoteStateSwitch, the 32-byte
proof hash follows the whole update. Payload length for n lockouts:
46 + 12n + 8·[root Some] + 8·[timestamp Some] bytes (434 max at n = 31).

**Correction 1 — there is no epoch field.** The design brief for this
slice specified epoch fields in the payload. `VoteStateUpdate` has none:
the processor learns the current epoch from the Clock sysvar at execution
time and checks the signer against the authorized voter for that epoch
(`process_vote_state_update` in solana-vote-program `vote_state/mod.rs`).

**Correction 2 — the account metas are two, not four.** The brief
specified (vote account writable, SlotHashes sysvar, Clock sysvar, vote
authority signer). That four-account list is the meta list of the *legacy*
`vote()` / `vote_switch()` builders. Agave's `update_vote_state()` and
`update_vote_state_switch()` builders take exactly two:

1. vote account — writable, non-signer
2. authorized voter — readonly, signer

This works because the processor does not take the sysvars from the
message: `VoteInstruction::UpdateVoteState` handling in
solana-vote-program's `vote_processor.rs` pulls SlotHashes and Clock from
the runtime sysvar cache before calling `process_vote_state_update`.
Agave's own Tower confirms the shape — `SwitchForkDecision::
to_vote_instruction` in solana-core `consensus.rs` calls
`vote_instruction::update_vote_state(vote_account, authorized_voter, v)`
with no sysvar arguments. `SolVote.voteTx` therefore emits a 3-key
message (authority, vote account, vote program); adding sysvar accounts
would produce transactions Agave itself never builds.

Two more processing facts that matter for later slices:

- UpdateVoteState is feature-gated: the processor rejects it unless the
  `allow_votes_to_directly_update_vote_state` feature is active (it is, on
  all current clusters).
- The on-chain acceptance check (`check_update_vote_state_slots_are_valid`)
  requires **every** proposed lockout slot to be present in the SlotHashes
  sysvar, and the update's `hash` to equal the sysvar hash of the newest
  proposed slot. Errors: VoteTooOld / SlotsMismatch / SlotHashMismatch.
  SlotHashes holds the most recent 512 (slot, hash) pairs
  (`MAX_SLOT_HASHES = 512`, solana-sdk `slot_hashes.rs` — "about 2.5
  minutes to get your vote in"), which bounds how stale a vote may be.

### The message our builder emits

Header (1, 0, 1): one required signature (the authorized voter, who is
also the fee payer and therefore writable), zero readonly signed, one
readonly unsigned (the vote program). Keys: [0] authority, [1] vote
account (writable), [2] vote program
(`Vote111111111111111111111111111111111111111`). One instruction:
program_id_index 2, account indices [1, 0] — vote account first, authority
second, matching the builder's meta order — then shortvec length + data.

### Vote account creation (for the rehearsal plan)

`create_account_with_config` (same instruction.rs) is two instructions:
a system `create_account` (payer → new vote account, owner = vote program,
space = `VoteState::size_of()` = **3762** bytes) and `InitializeAccount`
with metas [vote account (writable), Rent sysvar (readonly), Clock sysvar
(readonly), node pubkey (readonly, signer)]. `VoteInit` serializes as
node_pubkey ‖ authorized_voter ‖ authorized_withdrawer (32 bytes each) ‖
commission (u8), after discriminant 0. The rent-exempt minimum for 3762
bytes is (3762 + 128) × 6960 = 27,076,800 lamports ≈ 0.027 SOL (standard
rent schedule arithmetic, not a vote-source figure).

## Tower rules (as Agave implements them)

The encoder serializes whatever lockouts it is handed; legality is the
Tower's job (a later slice). The rules below are stated precisely enough
to implement from. Constants: `MAX_LOCKOUT_HISTORY = 31`,
`INITIAL_LOCKOUT = 2` (solana-program `src/vote/state/mod.rs`);
`VOTE_THRESHOLD_DEPTH = 8`, `VOTE_THRESHOLD_DEPTH_SHALLOW = 4`,
`SWITCH_FORK_THRESHOLD = 0.38`, `VOTE_THRESHOLD_SIZE = 2/3` (solana-core
`consensus.rs`; the size comes from `solana_runtime::commitment`).

**Lockout math.** A lockout with confirmation_count `cc` locks its slot
for `2^cc` slots: `last_locked_out_slot = slot + 2^cc`, and the slot is
locked out at slot `s` iff `last_locked_out_slot >= s`. A fresh vote
starts at cc = 1 (lockout 2).

**Recording a vote** (`VoteState::process_next_vote_slot`, used by both
the on-chain state machine and Tower's local copy):

1. Ignore the vote if its slot ≤ the last voted slot.
2. Pop expired votes from the back: while the newest lockout is not
   locked out at the new vote's slot, remove it (`pop_expired_votes`).
3. If the tower is full (31 entries), pop the front (oldest) entry and
   make its slot the new root; the validator earns one credit.
4. Push the new vote at cc = 1.
5. Double lockouts (`double_lockouts`): for the entry at index `i`
   (0 = oldest), if `stack_depth > i + cc`, increment its cc by 1.

So confirmation counts end up strictly decreasing from oldest to newest,
and the root is simply the lockout that falls off the front of a full
tower. In Tower, the root is always `Some` — `Tower::default` seeds it
with slot 0 — and `process_new_vote_state` notes the same invariant
("consensus.rs always sets a root for even empty towers"). An update with
root None against an on-chain state that already has a root is a
RootRollBack error.

**On-chain acceptance of a proposed state** (`process_new_vote_state`,
solana-vote-program `vote_state/mod.rs`) — a proposed `VoteStateUpdate`
must satisfy all of: lockouts non-empty and ≤ 31 (TooManyVotes); root
never decreases and never goes from Some to None (RootRollBack); every
lockout has 0 < cc ≤ 31 (ZeroConfirmations / ConfirmationTooLarge); slots
strictly increasing (SlotsNotOrdered); confirmation counts strictly
decreasing (ConfirmationsNotOrdered); consecutive lockouts satisfy
`next.slot <= prev.slot + 2^(prev.cc)` (NewVoteStateLockoutMismatch);
every lockout slot > the new root (SlotSmallerThanRoot); and against the
current on-chain state: no lockout may contradict an existing unexpired
lockout on another fork (LockoutConflict) and confirmation counts for
shared slots may not decrease (ConfirmationRollBack). Credits increment
when the root changes.

**Lockout check before voting** (`Tower::is_locked_out`): a candidate
slot is locked out if, after simulating the vote (the recording algorithm
above) on a clone of the tower, any remaining lockout slot is neither the
candidate nor one of its ancestors. Voting for a non-descendant of any
unexpired lockout is forbidden — this is the rule that makes double-voting
on competing forks impossible without waiting for expiry.

**Threshold check before voting** (`Tower::check_vote_stake_thresholds`):
simulate the vote, then for each (depth, size) pair — (4, 0.38) and
(8, 2/3) — take the lockout `depth` positions back from the newest
(`nth_recent_lockout(depth)`); if there is none, the check passes. Look up
the total stake that has voted for that lockout's slot *or any descendant
of it* (stakes roll up to ancestors); the check passes iff
`fork_stake / total_stake > size`. One exception: if the threshold
lockout's cc already exceeds the depth and the identical (slot, cc) was
present before this vote, the stake check is skipped. Intuition: you may
only deepen your vote on a fork once enough of the network's stake is
demonstrably locked onto that fork at that depth.

**Switching forks.** If the candidate is not a descendant of the last
voted slot, a switching proof is required (`make_check_switch_threshold_
decision`): the stake locked out on *other* forks (summed over each
competing fork's latest frozen bank) must be below
`SWITCH_FORK_THRESHOLD` (0.38) of total stake, else the decision is
FailedSwitchThreshold and the validator does not vote. A successful
switch is submitted as UpdateVoteStateSwitch with `Hash::default()` as
the proof hash in current Agave.

## The replay minimum — what must exist before any vote is honest

A vote is a signed assertion: *I executed this bank, its hash is the one
in my update, and I am locking myself out of conflicting forks for
2^cc slots.* This client cannot yet make that assertion truthfully: it
has no replay (Phase 4). The minimum state a voting build must track:

1. **Fork records.** For every observed slot: (slot, parent slot, bank
   hash, frozen-or-not). This is the ancestor relation that
   `is_locked_out` and the threshold checks consume, and the source of
   the `hash` field (the bank hash of the newest voted slot).
2. **A SlotHashes view.** The recent (slot, hash) list (≤ 512 entries) —
   needed both to build updates the on-chain check will accept and to
   pick a root that is an ancestor of every proposed lockout.
3. **Own tower state.** The lockout stack + root, advanced only by the
   recording algorithm above, persisted across restarts (Agave persists
   its Tower to disk and reconciles it against replayed state on boot;
   voting from a stale or reset tower is how validators get slashed).
4. **Root discipline.** Never vote at or below the root; never vote on a
   fork that does not descend from the root; the local root advances
   exactly when the tower pops its front entry, and is then also the
   replay/fork-choice root.

**Interim fork-state source (explicitly interim).** Until shreds and
replay exist, fork records and SlotHashes can only come from outside:
JSON-RPC (`getBlock` gives blockhash + parent slot per slot;
`getAccountInfo` on the SlotHashes sysvar account gives the (slot, hash)
list; `getAccountInfo` on our own vote account gives the on-chain tower
to reconcile against) and gossip CRDS (EpochSlots carries compressed slot
ranges per node; Vote CRDS values show other validators' landed votes).
Both are *other people's assertions* — fine for a devnet rehearsal and
for learning the shapes, not a basis for mainnet votes. **Final path**
(Phase 4): Turbine shreds → blockstore → replay → locally computed bank
hashes; SlotHashes derived from replayed banks. Nothing in this slice
changes that dependency: **the encoder is cluster-agnostic bytes, and
bytes are all it is.**

## Devnet rehearsal plan (next slices; nothing here was executed yet)

Ordered, with a gate per step. All keys devnet-only and valueless; the
local Agave install has `solana-keygen` but **no `solana` CLI binary**, so
account creation must go through our own transaction builder, not the CLI.

0. **Gate:** `tests/run_vote.sh` green (done in this slice: 3/3).
1. **Slice 2 code:** `SolVote.initTx` — one transaction carrying system
   create_account (space 3762, rent-exempt lamports, owner = vote
   program) + InitializeAccount (VoteInit layout above, metas above),
   signed by payer + vote account + node keys — plus byte vectors for it,
   same pattern as this slice. Plus a `lsc-vote` driver main modeled on
   `main_tpu.lean` (stdin record → build → `QC.run` to a TPU endpoint).
   **Gate:** init vectors byte-exact; driver builds.
2. **Devnet keypairs:** identity (= authorized voter), vote account,
   generated with `solana-keygen` into a dedicated, clearly-labeled
   devnet directory. These keys are generated *for the rehearsal only*,
   hold no value, and are never reused on mainnet. **Gate:** key files
   exist locally; pubkeys recorded in the rehearsal notes.
3. **Funding:** devnet faucet / `requestAirdrop` over JSON-RPC to the
   identity key (rent ≈ 0.027 SOL + fees; 1 devnet SOL is ample).
   **Gate:** `getBalance` confirms.
4. **Create + initialize the vote account** with `initTx`, submitted via
   the client's own QUIC TPU path to a devnet validator (entrypoint from
   `getClusterNodes`). **Gate:** `getAccountInfo` shows an initialized
   vote state whose node pubkey and authorized voter match step 2.
5. **First vote:** build a minimal legal update from RPC-observed state —
   root = an ancestor slot from the SlotHashes sysvar, one lockout
   (recent slot s, cc 1), hash = the sysvar hash for s — and submit it
   with `lsc-vote` via QUIC TPU. **Gate:** the transaction lands
   (`getSignatureStatuses`) and the vote account's on-chain state shows
   exactly the proposed lockouts and root.
6. **Second vote:** advance the tower (two lockouts, doubled cc on the
   first, root unchanged), exercising the recording algorithm's predicted
   state. **Gate:** decoded on-chain state matches the client's
   prediction field for field.

## Mainnet gates — owner decisions, not crossed in this slice

None of these are engineering defaults; each is an explicit decision for
the owner, and mainnet voting waits for all of them *and* for Phase 4
replay:

- **A public-UDP host.** This VM sits behind NAT with no reachable public
  gossip address — Agave's `verify_gossip_addr` gate is why the Phase 3
  firehose sees zero packets here. A mainnet validator needs a host with
  public UDP (gossip + Turbine + TPU). Buying/choosing that host is the
  owner's call.
- **A local validator keypair exception.** The standing rule is
  browser-signing only, with narrow named exceptions. A validator's
  identity, vote-account, and authorized-voter keys must exist as local
  keypairs on the validator host — a *new* exception class, to be granted
  explicitly and scoped to the validator host.
- **Real money for rent and vote fees.** ≈ 0.027 SOL vote-account rent
  (one-time) plus vote transaction fees: at the 5,000-lamport base fee,
  voting every slot would cost ≈ 2.2 SOL/day; budget on the order of
  1 SOL/day. Funding the identity key is the owner's step.
- **Stake delegation.** An unstaked vote account's votes land but carry
  no weight — no threshold contribution, no credits value. Meaningful
  mainnet participation needs stake delegated to the vote account, which
  is the owner's capital decision.
- **Phase 4.** Even with all of the above, this client must not vote on
  mainnet until it replays: voting on RPC-supplied hashes would be
  signing assertions it never verified.

## What this slice is not

- No replay, no SVM, no accounts DB (Phase 4 untouched).
- No Tower implementation: the recording/threshold/switch rules above are
  specified and source-cited, not coded. The encoder will happily
  serialize an illegal tower; legality is enforced on-chain (and, later,
  by our Tower).
- No shreds, no erasure recovery — the fork-state source for now is the
  interim RPC/gossip path described above.
- No transactions sent anywhere; no keypairs generated; the test keys are
  fixed byte patterns (0x22·32 seed) that control nothing.
- `updateDataSwitch` is written but has no byte vector yet, and the
  compact update variants (discriminants 12/13) are not implemented.
- Nothing here is committed; README and the earlier PHASE docs are
  untouched, per the slice's constraints.

## Sources (all read during this session, via docs.rs source views)

- solana-program 1.18.4, `src/vote/state/mod.rs` — VoteStateUpdate,
  Lockout, MAX_LOCKOUT_HISTORY, INITIAL_LOCKOUT, VoteState::size_of,
  VoteInit.
- solana-vote-interface (current), `state/mod.rs` — same VoteStateUpdate
  layout (frozen-abi digest GwJfVFsATSj7nvKwtUkHYzqPRaPY6SLxPGXApuCya3x5
  in 1.18.4).
- solana-program 2.1.2, `src/vote/instruction.rs` — VoteInstruction enum
  order; `update_vote_state` / `update_vote_state_switch` (2 metas),
  `vote` / `vote_switch` (4 metas), `initialize_account` metas,
  `create_account_with_config`. (A 1.18-era mirror of the same file
  agrees on discriminants 0–13.)
- solana-vote-program 1.11.10, `vote_state/mod.rs` —
  `process_vote_state_update`, `check_update_vote_state_slots_are_valid`,
  `process_new_vote_state`, `process_next_vote_slot`, `double_lockouts`,
  `pop_expired_votes`.
- solana-vote-program 1.9.7, `vote_processor.rs` — sysvar-cache reads for
  UpdateVoteState; `allow_votes_to_directly_update_vote_state` gate.
- solana-core 1.18.0, `consensus.rs` — Tower, VOTE_THRESHOLD_DEPTH (8),
  VOTE_THRESHOLD_DEPTH_SHALLOW (4), SWITCH_FORK_THRESHOLD (0.38),
  `check_vote_stake_threshold(s)`, `is_locked_out`,
  `make_check_switch_threshold_decision`, Tower root always Some.
- solana-sdk, `slot_hashes.rs` — MAX_SLOT_HASHES = 512.
