# Phase 5, slice 2 — mainnet voting bring-up: identity, Tower, submission loop

Status as of 2026-11-28. Slice 1 (the vote instruction encoder + signed
vote transaction, byte-anchored against Agave fixtures) is in
PHASE5-VOTING.md. This slice adds everything needed to actually vote on
mainnet: a validator identity, the Tower/fork-choice decision logic, a
vote-account creation transaction, a switch transaction, and a
fail-closed submission loop. **Nothing has been funded or submitted
yet** — the on-chain steps wait on the dev funding the identity (see
"Funding checkpoint" below).

## Identity (Stage 1)

**Keys regenerated 2026-12-04.** The 2026-11-28 pair (identity
`Bo4AgZ7XfCTZzhBSP29DP629d7Hc4ZXR4kpr2TFvuYxL`, vote
`9QG7ytLNGAZgzcC6s4PT2uGrjeScyzB1uxSR79Xt4ZH7`) could not be found anywhere on the
box or the dev's Mac after a full-filesystem search, and neither address
ever held a balance or an account on mainnet, so nothing is stranded.
They were replaced by a fresh pair (solana-keygen format, 0600, in
`~/.vulcan/wallets/`) and every reference below and in
`scripts/vote_loop.py` now points at the new addresses. `vote_loop.py`
accepts both the solana-keygen array format and the old vulcan object
format, and refuses to run if a wallet file does not derive its recorded
pubkey.

Originally generated 2026-11-28 following the workspace's scoped local-wallet
conventions (`~/.vulcan/wallets/`, 0600, directly loadable, same format
as clawd-buyer). This is a dev-approved exception to the browser-signing
rule, scoped to exactly these two keypairs and to voting only.

| Role | Name | Public key |
| --- | --- | --- |
| Validator identity (node pubkey, authorized voter, authorized withdrawer, fee payer) | `lean-validator` | `8iFRYZ4HFy8ehaSSNDz5ADob2hjWMUsLg62aQysU52m9` |
| Vote account | `lean-vote` | `5Ro2MvJRW6wx4hFtD1NzAqSug1m1p8xBh8dd9vhXvHRf` |

Account setup choices (Agave `create_account_with_config`):
- One transaction: System `create_account` (space 3762 =
  `VoteState::size_of()`, owner = vote program) + vote
  `InitializeAccount`. Built by `prog/solana/init.lean`
  (`SolVoteInit.initTx`), byte-anchored by `tests/run_init.sh`.
- Authorized voter = identity (the identity key itself votes; no
  separate voter key to manage), authorized withdrawer = identity,
  node pubkey = identity.
- **Commission = 100.** This validator exists to vote its own stake,
  not to solicit delegation; 100% commission says exactly that.

Verified live on mainnet (2026-11-28, via the owner's Helius helper):
- Rent-exempt minimum, 3762-byte vote account: **27,076,800 lamports
  (0.0270768 SOL)**; 200-byte stake account: 2,282,880; 0-byte account:
  890,880.
- **Minimum delegation (`getStakeMinimumDelegation`): 1,000,000,000
  lamports = 1 SOL.** A stake delegation below 1 SOL is rejected by
  the stake program on current mainnet — this sets the floor for the
  stake decision.

## Funding checkpoint (the dev's single action)

Fund the identity **`8iFRYZ4HFy8ehaSSNDz5ADob2hjWMUsLg62aQysU52m9`**
with **2.05 SOL**. No existing wallet funds it; the transfer is the
dev's.

| Item | Amount | Notes |
| --- | --- | --- |
| Vote account rent | 0.0270768 SOL | one-time; moves into the vote account at creation |
| Create+init tx fee | 0.00001 SOL | 2 signatures × 5,000 lamports |
| Identity rent floor | (0.00089088 SOL) | keep the identity above rent-exempt; part of the float |
| Vote-fee float | ≈ 2.02 SOL | each vote tx costs 5,000 lamports (1 signature) |

What the float covers, honestly: the dev-approved budget is ~1 SOL/day
of vote fees. At that burn the float lasts ~2 days. The theoretical
maximum (a vote landing every slot, ~432,000 slots/day) is ~2.16
SOL/day, which would drain it in under a day — the loop therefore also
refuses to vote when the identity balance falls below 0.05 SOL.

**Stake is a separate call** (not in the 2.05 SOL): the protocol
minimum delegation is 1 SOL, so the sane starting figure is exactly
**1 SOL delegated** (+ 0.00228288 SOL stake-account rent, + one
create/delegate tx fee ≈ 0.00001 SOL ≈ **1.0023 SOL total**), from the
identity or any funding source the dev names, once he names the amount.

## Tower + fork choice (Stage 2)

`prog/solana/tower.lean` (namespace `SolTower`) implements the
PHASE5-VOTING.md rules against a 528-byte tower block whose lockout
records are exactly `SolVote`'s input format:

- `record` — Agave `process_next_vote_slot`: ignore slots ≤ last
  voted; pop expired lockouts (a lockout (slot, cc) is locked out
  through slot + 2^cc); when the tower is full (31), the oldest
  lockout falls off the front and becomes the root; push at cc = 1;
  one doubling pass (entry i gains +1 cc iff depth > i + cc).
- `canVote` — simulate the recording on a scratch tower, then every
  remaining lockout slot must be the candidate or one of its ancestors
  in the fork table (Agave `is_locked_out`, negated).
- `thresholdOk` — `check_vote_stake_thresholds` for (depth 8, 2/3) and
  (depth 4, 0.38), including the skip rule (cc already exceeds the
  depth and the identical (slot, cc) was present before this vote).
- `switchOk` — `make_check_switch_threshold_decision`: no switch
  needed when the candidate descends from the last voted slot;
  otherwise the switch is permitted iff other-fork stake < 38% of
  total, and is submitted as `UpdateVoteStateSwitch` with
  Hash::default() proof — built by `prog/solana/switch.lean`
  (`SolVoteSwitch.voteTxSwitch`), byte-anchored by
  `tests/run_switch.sh`.

Tests: `tests/run_tower.sh` (9/9) compares the whole 528-byte tower
block against an independent Python implementation of the same rules
(`scripts/gen_tower_expected.py`) across expiry boundary, doubling
chain, root advancement, ignore-old, fork lockout, threshold + skip
rule, switch, and fraction scenarios.

One implementation lesson worth keeping: in this codebase a function's
return value doubles as the effect token. A *pure* helper's result
(fracGt/fracLt) must never be threaded as the token into the next
effect — it orphans the real chain and the compiler silently drops
every effect that fed only into it. Pure results go in conditions;
the live token goes in the token slot.

## Submission loop

`prog/solana/main_vote.lean` builds the `lsc-vote` binary
(`scripts/build_vote.sh`): it reads one binary record on stdin —
mode 0 builds the create+init tx, mode 1 runs the Tower decision
(canVote → thresholds, else switch check) and builds the signed vote
or switch tx from the post-vote tower — and prints `decision=`,
`switch=`, `tx=` (hex), `tower=` (hex of the post-vote tower block).

`scripts/vote_loop.py` drives it:

- RPC only through `~/workspace/solana-rpc/helius_mainnet_rpc.py`.
- Reconciles the local tower mirror (`~/.vulcan/lean-vote-state/`,
  0700, atomic writes) against the on-chain vote account every cycle;
  any mismatch halts (a missing local mirror adopts the chain state).
- Candidate = newest **rooted** SlotHashes sysvar slot. The update
  hash is the slot's **bank hash from the sysvar** — what the vote
  program checks. It is *not* the getBlock blockhash (a PoH entry
  hash); the two differ by construction.
- Fork chain via getBlock parent links (cached; parents are
  immutable), guaranteed complete down to the oldest lockout before
  the binary is consulted.
- Stake inputs from getVoteAccounts; unknown ancestry counts against
  the fork (thresholds only get stricter). Stakes are passed to the
  binary scaled to 1,000,000-lamport units so the u64 fraction
  products cannot overflow.
- Fail-closed: RPC disagreement, stale/expired blockhash, tower
  mismatch, unparseable accounts, identity balance < 0.05 SOL, or a
  Tower skip decision all result in "skip, log, submit nothing".
- Arming: submission requires **both** `--live` and
  `LEAN_VOTE_LIVE=1`. Default is dry-run (tx built, signature shown,
  tower not advanced). Seeds travel only over the binary's stdin.

Pre-funding behavior verified live 2026-11-28: `status` reads the
cluster correctly (identity balance 0, vote account NOT CREATED);
`run` skips cleanly; `init` refuses with the exact funding shortfall.

## Running it on Fly (dry-run first)

`deploy/vote/` builds the Lean binary from source and runs
`vote_loop.py` on a small always-on Fly machine in the 8 Bit org, in
**dry-run** by default. Keys are Fly secrets set at deploy time only
(never in the image or repo); the RPC is `HELIUS_RPC_URL` (a Fly
secret); the tower state lives on a 1 GB volume. See
`deploy/vote/README.md` for the exact launch steps and the approval gate
before `init --live`, staking and `run --live`.

## Stage 3 (after funding)

1. `vote_loop.py init --live` (with `LEAN_VOTE_LIVE=1`): create +
   initialize the vote account, verify on-chain state (owner = vote
   program, node = identity).
2. Dev names the stake amount; create the stake account and delegate
   (protocol minimum 1 SOL; proposal: exactly 1 SOL to start).
3. `vote_loop.py run --live`: first live vote when Tower allows;
   record the first landed vote transaction signature here as the
   milestone proof.

## Files

New in this slice: `prog/solana/{tower,init,switch,main_vote}.lean`,
`scripts/{gen_tower_expected,gen_init_expected,gen_switch_expected}.py`,
`scripts/{vote_loop.py,build_vote.sh}`,
`tests/{run_tower,run_init,run_switch}.sh`,
`tests/solana/{tower,init,switch}_vectors.lean` (+ generated
`*_expected.lean`). `bench.sh`'s correctness list now includes
run_tower, run_init, run_switch. Slice 1 files (`prog/solana/vote.lean`
and its fixtures) are untouched.
