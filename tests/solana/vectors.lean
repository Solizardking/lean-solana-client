-- tests/solana/vectors.lean -- correctness anchors for the vote encoder.
--   upd-bytes  UpdateVoteState payload == hand-computed bincode (78 B)
--   upd-none   root None + timestamp Some payload == hand-computed (66 B)
--   vote-tx    full signed tx: length 281, message == hand-computed (216 B),
--              authority key == independently derived key, signature verifies
--              via Ed.verify and a tampered signature is rejected
-- Expected bytes are constructed independently in
-- scripts/gen_vote_expected.py (pure-Python bincode; the authority pubkey is
-- derived there with a pure-Python ed25519 that is self-checked against
-- RFC 8032 TEST 1). Fixed inputs: authority seed 0x22*32, vote account
-- 0x33*32, blockhash 0x44*32, update hash 0xAA*32.
-- Prints one PASS/FAIL line per test; tests/run_vote.sh greps them.

open PP

def report (name : String) (ok w : UInt64) : UInt64 :=
  if ok == 1 then
    let w := writeStr 1 "PASS " w
    let w := writeStr 1 name w
    writeStr 1 "\n" w
  else
    let w := writeStr 1 "FAIL " w
    let w := writeStr 1 name w
    writeStr 1 "\n" w

partial def vCmp (a b n w : UInt64) : UInt64 :=
  if n == 0 then 1
  else
    let x := load8 a w
    let y := load8 b x
    if x == y then vCmp (a + 1) (b + 1) (n - 1) y else 0

def lsc_main (w : UInt64) : UInt64 :=
  let auxB := bytesAlloc 65536 w
  let aux := bytesPtr auxB w
  let outB := bytesAlloc 4096 aux
  let out := bytesPtr outB aux
  let expB := bytesAlloc 4096 out
  let exp := bytesPtr expB out
  let bufB := bytesAlloc 4096 exp
  let buf := bytesPtr bufB exp
  -- fixed inputs
  let w := CU.fill aux 0x22 32 buf            -- authority seed
  let w := CU.fill (aux + 32) 0x33 32 w       -- vote account pubkey
  let w := CU.fill (aux + 64) 0x44 32 w       -- recent blockhash
  let w := CU.fill (aux + 96) 0xAA 32 w       -- update hash
  let w := VE.put_voteProg (aux + 128) w      -- vote program id bytes
  let w := VE.put_authPk (aux + 160) w        -- expected authority pubkey
  -- lockout records (16 B each: slot u64, confirmation_count u64)
  let w := store64 (aux + 256) 100 w          -- vector 1: (100, 1), (101, 2)
  let w := store64 (aux + 264) 1 w
  let w := store64 (aux + 272) 101 w
  let w := store64 (aux + 280) 2 w
  let w := store64 (aux + 320) 7 w            -- vector 2: (7, 31)
  let w := store64 (aux + 328) 31 w
  let w := CU.zero (aux + 352) 32 w           -- vector 2 hash = 0*32

  -- T1: upd-bytes (lockouts [(100,1),(101,2)], root Some 99, no timestamp)
  let l1 := SolVote.updateData (aux + 256) 2 1 99 (aux + 96) 0 0 out w
  let w := VE.put_updData1 exp l1
  let eq := vCmp out exp 78 w
  let w := report "upd-bytes" (if l1 == 78 && eq == 1 then 1 else 0) eq

  -- T2: upd-none (lockout [(7,31)], root None, timestamp Some 1700000000)
  let l2 := SolVote.updateData (aux + 320) 1 0 0 (aux + 352) 1 1700000000 out w
  let w := VE.put_updData2 exp l2
  let eq := vCmp out exp 66 w
  let w := report "upd-none" (if l2 == 66 && eq == 1 then 1 else 0) eq

  -- T3: vote-tx (vector 1 as a complete signed transaction)
  let tl := SolVote.voteTx aux (aux + 32) (aux + 128) (aux + 64)
    (aux + 256) 2 1 99 (aux + 96) 0 0 out buf w
  let w := VE.put_voteMsg exp tl
  let eqm := vCmp (out + 65) exp 216 w        -- message bytes exact
  let sc := load8 out eqm                     -- signature count == 1
  let w := Ed.publicKey aux (aux + 192) sc    -- derived authority key
  let eqp := vCmp (aux + 192) (aux + 160) 32 w
  let ok := Ed.verify (aux + 192) (out + 65) 216 (out + 1) buf eqp
  let b := load8 (out + 1) ok
  let w := store8 (out + 1) (b ^^^ 1) b       -- tamper one signature bit
  let ok2 := Ed.verify (aux + 192) (out + 65) 216 (out + 1) buf w
  let w := report "vote-tx"
    (if tl == 281 && sc == 1 && eqm == 1 && eqp == 1 && ok == 1 && ok2 == 0
     then 1 else 0) ok2
  after w 0
