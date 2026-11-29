/-! `UpdateVoteStateSwitch` transaction builder — the fork-switch
    counterpart of `SolVote.voteTx` (prog/solana/vote.lean, slice 1).
    Kept in its own file so slice 1 stays untouched: the message shape is
    identical (one signature, header (1, 0, 1), keys [voter, vote
    account, vote program], metas [vote writable, voter signer]); only
    the instruction payload differs — `SolVote.updateDataSwitch`
    (discriminant 9) appends the 32-byte switch proof hash after the
    VoteStateUpdate. Per PHASE5-VOTING.md, a switch decided by the 38%
    threshold rule carries Hash::default() (32 zero bytes) as the proof;
    the update's own hash field is the candidate slot's bank hash. -/
namespace SolVoteSwitch
open LSC QC

/-- writes a complete signed legacy transaction carrying one
    `UpdateVoteStateSwitch` instruction at `out`; returns its length.
    Arguments mirror `SolVote.voteTx`, plus `proof` pointing at the
    32-byte proof hash (zeros for a threshold-decided switch). `buf` is
    scratch, same convention as `SolVote.voteTx` -/
def voteTxSwitch (seed vote prog blockhash locks n rootFlag root hsh
    tsFlag ts proof out buf w : UInt64) : UInt64 :=
  let pk := buf
  let w := Ed.publicKey seed pk w
  let dlen := 46 + 12 * n + (if rootFlag == 0 then 0 else 8)
    + (if tsFlag == 0 then 0 else 8) + 32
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
  let p := SolVote.wrShortVec p dlen
  let dl := SolVote.updateDataSwitch locks n rootFlag root hsh tsFlag ts
    proof p p
  let p := after dl (p + dlen)
  let mlen := p - m
  let w := store8 out 1 p
  let w := Ed.sign seed pk m mlen (out + 1) (buf + 64) w
  after w (65 + mlen)
end SolVoteSwitch
