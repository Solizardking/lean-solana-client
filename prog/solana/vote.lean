/-! Solana vote transaction: one Vote program `UpdateVoteState` instruction, signed
    with the lsc ed25519, built exactly the way `SolTx.transfer` builds its transfer.

    Payload: `VoteInstruction::UpdateVoteState` in the vote program's bincode form
    (Agave solana-program `src/vote/instruction.rs`, built with
    `Instruction::new_with_bincode`; `VoteStateUpdate` layout from
    `src/vote/state/mod.rs`):
      u32 8 · u64 lockout count · per lockout (u64 slot ‖ u32 confirmation_count) ·
      root option (0 | 1 ‖ u64 slot) · hash 32 · timestamp option (0 | 1 ‖ i64).
    There is no epoch field — the vote processor takes the epoch from the Clock
    sysvar at execution time.

    The instruction carries exactly two account metas, per Agave's
    `vote_instruction::update_vote_state` builder: the vote account (writable) and
    the authorized voter (readonly signer). SlotHashes and Clock are NOT message
    accounts for this instruction; the processor reads them from the sysvar cache.
    (The four-account form — vote, SlotHashes, Clock, authority — belongs to the
    legacy `Vote` / `VoteSwitch` builders.) See PHASE5-VOTING.md.

    Message: [1][sig 64][msg]; msg = header (1 signer, 0 ro-signed, 1 ro-unsigned) ·
    3 keys (authority, vote account, vote program) · recent blockhash · 1 instruction
    (prog 2, accts [1, 0], data as above). -/
namespace SolVote
open LSC QC

/-- writes `n` lockouts at `p` from records at `src` (16 bytes each: slot u64 at +0,
    confirmation_count u64 at +8 — only its low 32 bits are written, matching the
    on-wire u32). Returns the advanced cursor. -/
partial def wrLocks (p src n : UInt64) : UInt64 :=
  if n == 0 then p
  else
    let s := load64 src p
    let p := after (store64 p s s) (p + 8)
    let c := load64 (src + 8) p
    let p := after (store32 p c p) (p + 4)
    wrLocks p (src + 16) (n - 1)

/-- shortvec (LEB128) length writer, for the instruction data length -/
partial def wrShortVec (p v : UInt64) : UInt64 :=
  if v < 128 then w8 p v
  else wrShortVec (w8 p ((v &&& 0x7f) ||| 0x80)) (v >>> 7)

/-- shared serializer core: discriminant `disc` (8 = UpdateVoteState,
    9 = UpdateVoteStateSwitch), then the VoteStateUpdate fields. `rootFlag` and
    `tsFlag` are 0 (None) or 1 (Some); `ts` is the timestamp's i64 bit pattern.
    Returns the payload length. -/
def updCore (disc locks n rootFlag root hsh tsFlag ts out w : UInt64) : UInt64 :=
  let p := after w out
  let p := after (store32 p disc p) (p + 4)
  let p := after (store64 p n p) (p + 8)
  let p := wrLocks p locks n
  let p := w8 p rootFlag
  let p := if rootFlag == 0 then p else after (store64 p root p) (p + 8)
  let p := wcp p hsh 32
  let p := w8 p tsFlag
  let p := if tsFlag == 0 then p else after (store64 p ts p) (p + 8)
  p - out

/-- serializes an `UpdateVoteState` instruction payload at `out`; returns its
    length: 46 + 12n + 8 if root is Some + 8 if timestamp is Some -/
def updateData (locks n rootFlag root hsh tsFlag ts out w : UInt64) : UInt64 :=
  updCore 8 locks n rootFlag root hsh tsFlag ts out w

/-- serializes an `UpdateVoteStateSwitch` payload at `out`: discriminant 9, the
    same VoteStateUpdate fields, then the 32-byte switch proof hash. Returns its
    length -/
def updateDataSwitch (locks n rootFlag root hsh tsFlag ts proof out w : UInt64) : UInt64 :=
  let l := updCore 9 locks n rootFlag root hsh tsFlag ts out w
  let p := wcp (after l (out + l)) proof 32
  p - out

/-- writes a complete signed legacy transaction carrying one `UpdateVoteState`
    instruction at `out`; returns its length. `seed` is the authorized voter's
    ed25519 seed (the voter is also the fee payer); `vote` and `prog` point at the
    32-byte vote account pubkey and vote program id; `buf` is scratch, same
    convention as `SolTx.transfer` -/
def voteTx (seed vote prog blockhash locks n rootFlag root hsh tsFlag ts out buf w : UInt64) : UInt64 :=
  let pk := buf
  let w := Ed.publicKey seed pk w
  let dlen := 46 + 12 * n + (if rootFlag == 0 then 0 else 8) + (if tsFlag == 0 then 0 else 8)
  let m := out + 65
  let p := w8 (after w m) 1
  let p := w8 p 0
  let p := w8 p 1
  let p := w8 p 3
  let p := wcp p pk 32
  let p := wcp p vote 32
  let p := wcp p prog 32
  let p := wcp p blockhash 32
  let p := w8 p 1
  let p := w8 p 2
  let p := w8 p 2
  let p := w8 p 1
  let p := w8 p 0
  let p := wrShortVec p dlen
  let dl := updateData locks n rootFlag root hsh tsFlag ts p p
  let p := after dl (p + dlen)
  let mlen := p - m
  let w := store8 out 1 p
  let w := Ed.sign seed pk m mlen (out + 1) (buf + 64) w
  after w (65 + mlen)
end SolVote
