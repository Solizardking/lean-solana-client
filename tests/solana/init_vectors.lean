-- tests/solana/init_vectors.lean -- correctness anchor for the vote
-- account creation transaction (prog/solana/init.lean). The expected
-- message is constructed field by field in scripts/gen_init_expected.py
-- from Agave's create_account_with_config layouts. Fixed inputs:
-- payer seed 0x22*32, vote seed 0x33*32, blockhash 0x44*32,
-- lamports 27,076,800 (live mainnet rent-exempt minimum for 3762 B),
-- commission 100. Checks: total length, signature count, message
-- byte-exact, and both signatures verify via Ed.verify against the
-- independently derived pubkeys.
-- Prints one PASS/FAIL line; tests/run_init.sh greps it.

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
  let bufB := bytesAlloc 65536 exp
  let buf := bytesPtr bufB exp
  -- fixed inputs
  let w := CU.fill aux 0x22 32 buf            -- payer (identity) seed
  let w := CU.fill (aux + 32) 0x33 32 w       -- vote account seed
  let w := CU.fill (aux + 64) 0x44 32 w       -- recent blockhash
  let w := IE.put_voteProg (aux + 96) w
  let w := IE.put_rentSv (aux + 128) w
  let w := IE.put_clockSv (aux + 160) w
  let w := IE.put_payerPk (aux + 192) w       -- expected payer pubkey
  let w := IE.put_votePk (aux + 224) w        -- expected vote pubkey
  let tl := SolVoteInit.initTx aux (aux + 32) (aux + 96) (aux + 128)
    (aux + 160) (aux + 64) 27076800 100 out buf w
  let w := IE.put_initMsg exp tl
  let eqm := vCmp (out + 129) exp 394 w       -- message bytes exact
  let sc := load8 out eqm                     -- signature count == 2
  let ok1 := Ed.verify (aux + 192) (out + 129) 394 (out + 1) (buf + 32768) sc
  let ok2 := Ed.verify (aux + 224) (out + 129) 394 (out + 65) (buf + 32768) ok1
  let w := report "init-tx"
    (if tl == 523 && sc == 2 && eqm == 1 && ok1 == 1 && ok2 == 1
     then 1 else 0) ok2
  after w 0
