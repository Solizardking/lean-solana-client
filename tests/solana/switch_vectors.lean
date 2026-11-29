-- tests/solana/switch_vectors.lean -- correctness anchor for the
-- UpdateVoteStateSwitch transaction (prog/solana/switch.lean). The
-- expected message is constructed field by field in
-- scripts/gen_switch_expected.py. Fixed inputs mirror the vote
-- vectors: authority seed 0x22*32, vote account bytes 0x33*32,
-- blockhash 0x44*32, lockouts [(100, 1), (101, 2)], root Some(99),
-- update hash 0xAA*32, no timestamp, proof 0xBB*32.
-- Checks: total length (313), signature count, message byte-exact,
-- signature verifies via Ed.verify.
-- Prints one PASS/FAIL line; tests/run_switch.sh greps it.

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
  let lkB := bytesAlloc 4096 exp
  let lk := bytesPtr lkB exp
  let bufB := bytesAlloc 4096 lk
  let buf := bytesPtr bufB lk
  -- fixed inputs (mirror scripts/gen_switch_expected.py)
  let w := CU.fill aux 0x22 32 buf            -- authority seed
  let w := CU.fill (aux + 32) 0x33 32 w       -- vote account bytes
  let w := SE.put_voteProg (aux + 64) w
  let w := CU.fill (aux + 96) 0x44 32 w       -- recent blockhash
  let w := store64 lk 100 w                   -- lockout records (slot, cc)
  let w := store64 (lk + 8) 1 w
  let w := store64 (lk + 16) 101 w
  let w := store64 (lk + 24) 2 w
  let w := CU.fill (aux + 128) 0xAA 32 w      -- update hash
  let w := CU.fill (aux + 160) 0xBB 32 w      -- proof hash
  let w := SE.put_authPk (aux + 192) w        -- expected authority pubkey
  let tl := SolVoteSwitch.voteTxSwitch aux (aux + 32) (aux + 64)
    (aux + 96) lk 2 1 99 (aux + 128) 0 0 (aux + 160) out buf w
  let w := SE.put_switchMsg exp tl
  let eqm := vCmp (out + 65) exp 248 w        -- message bytes exact
  let sc := load8 out eqm                     -- signature count == 1
  let ok := Ed.verify (aux + 192) (out + 65) 248 (out + 1) (buf + 2048) sc
  let w := report "switch-tx"
    (if tl == 313 && sc == 1 && eqm == 1 && ok == 1 then 1 else 0) ok
  after w 0
