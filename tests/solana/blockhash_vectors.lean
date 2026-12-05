-- tests/solana/blockhash_vectors.lean -- correctness anchors for the
-- blockhash-injection port (prog/solana/blockhash.lean, spec and theorems
-- in Poc/Blockhash.lean), mirroring the test in Listen's blockhash-cache
-- crate: build a transaction with one blockhash, inject another, and the
-- message must equal the message of a transaction built with the second
-- blockhash from the start.
--   bh-transfer  SolTx.transfer: offset == out+165, injected message ==
--                directly-built message (150 B), length still 215, and
--                the original signature no longer verifies over the
--                injected message (injection is pre-signing only)
--   bh-vote      SolVote.voteTx (vector-1 update): same checks, message
--                216 B, length still 281
--   bh-zero-guard isZero / usable: zero hash is not usable, 0x44 / 0x55
--                hashes are
-- Fixed inputs follow tests/solana/vectors.lean: authority seed 0x22*32,
-- vote account 0x33*32, blockhash 0x44*32, update hash 0xAA*32; the
-- injected blockhash is 0x55*32.
-- Prints one PASS/FAIL line per test; tests/run_blockhash.sh greps them.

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
  let w := CU.fill aux 0x22 32 buf            -- seed / authority seed
  let w := CU.fill (aux + 32) 0x33 32 w       -- recipient / vote account
  let w := CU.fill (aux + 64) 0x44 32 w       -- original blockhash
  let w := CU.fill (aux + 96) 0x55 32 w       -- injected blockhash
  let w := CU.fill (aux + 128) 0xAA 32 w      -- vote update hash
  let w := VE.put_voteProg (aux + 160) w      -- vote program id bytes
  let w := CU.zero (aux + 192) 32 w           -- the zero hash
  let w := store64 (aux + 256) 100 w          -- lockouts: (100, 1), (101, 2)
  let w := store64 (aux + 264) 1 w
  let w := store64 (aux + 272) 101 w
  let w := store64 (aux + 280) 2 w

  -- T1: bh-transfer
  let tl := SolTx.transfer aux (aux + 32) (aux + 64) 1000 out buf w
  let bp := SolBlockhash.bhPtr out tl
  let w := SolBlockhash.inject out (aux + 96) bp
  let tl2 := SolTx.transfer aux (aux + 32) (aux + 96) 1000 exp buf w
  let eqm := vCmp (out + 65) (exp + 65) 150 tl2   -- messages byte-equal
  let w := Ed.publicKey aux (aux + 224) eqm      -- signer pubkey
  let okv := Ed.verify (aux + 224) (out + 65) 150 (out + 1) buf w
  let w := report "bh-transfer"
    (if tl == 215 && tl2 == 215 && bp == out + 165 && eqm == 1 && okv == 0
     then 1 else 0) okv

  -- T2: bh-vote (vector-1 update, as in tests/solana/vectors.lean T3)
  let vl := SolVote.voteTx aux (aux + 32) (aux + 160) (aux + 64)
    (aux + 256) 2 1 99 (aux + 128) 0 0 out buf w
  let bp := SolBlockhash.bhPtr out vl
  let w := SolBlockhash.inject out (aux + 96) bp
  let vl2 := SolVote.voteTx aux (aux + 32) (aux + 160) (aux + 96)
    (aux + 256) 2 1 99 (aux + 128) 0 0 exp buf w
  let eqm := vCmp (out + 65) (exp + 65) 216 vl2  -- messages byte-equal
  let w := report "bh-vote"
    (if vl == 281 && vl2 == 281 && bp == out + 165 && eqm == 1
     then 1 else 0) eqm

  -- T3: bh-zero-guard
  let z := SolBlockhash.isZero (aux + 192) 32 w
  let u0 := SolBlockhash.usable (aux + 192) z
  let u1 := SolBlockhash.usable (aux + 64) u0
  let u2 := SolBlockhash.usable (aux + 96) u1
  let w := report "bh-zero-guard"
    (if z == 1 && u0 == 0 && u1 == 1 && u2 == 1 then 1 else 0) u2
  after w 0
