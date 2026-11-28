-- tests/solana/vectors.lean -- correctness anchors for the vote encoder.
--   upd-bytes     UpdateVoteState payload == hand-computed bincode (78 B)
--   upd-none      root None + timestamp Some payload == hand-computed (66 B)
--   vote-tx       full signed tx: length 281, message == hand-computed (216 B),
--                 authority key == independently derived key, signature verifies
--                 via Ed.verify and a tampered signature is rejected
--   vote-tx-agave the vote-tx transaction, all 281 bytes including the
--                 signature, == the transaction built by Agave's own crates
--   upd-switch    UpdateVoteStateSwitch payload == Agave fixture (110 B):
--                 discriminant 9, vector-1 update, trailing proof hash
--   vote-tx-31    full 31-lockout tower as a signed tx: 638 bytes == Agave
--                 fixture incl. signature (multi-byte shortvec data length),
--                 signature verifies via Ed.verify, tampered sig rejected
-- Expected bytes for the first three come from scripts/gen_vote_expected.py
-- (pure-Python bincode; the authority pubkey is derived there with a
-- pure-Python ed25519 that is self-checked against RFC 8032 TEST 1). The
-- last three compare against fixtures produced by Agave's own Rust crates
-- (solana-vote-interface 6.1.0 / solana-transaction 4.2.0, Agave v4.3.0's
-- locked versions) -- see tests/solana/fixtures/README.md. Fixed inputs:
-- authority seed 0x22*32, vote account 0x33*32, blockhash 0x44*32, update
-- hash 0xAA*32, switch proof hash 0xBB*32.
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

/-- fills 31 lockout records at `base` (16 B each): slots 2000..=2030 with
    confirmation counts 31..=1 -- the full-tower fixture inputs, matching
    scripts/vote_fixtures (Agave side) exactly -/
partial def fillTower (base i w : UInt64) : UInt64 :=
  if i == 31 then w
  else
    let w := store64 (base + i * 16) (2000 + i) w
    let w := store64 (base + i * 16 + 8) (31 - i) w
    fillTower base (i + 1) w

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

  -- T4: vote-tx-agave (T3's tamper check flipped a signature bit in
  -- `out`, so rebuild the identical transaction -- Ed.sign is
  -- deterministic -- and compare all 281 bytes, signature included,
  -- against Agave's own transaction for the same inputs: Agave-side
  -- agreement on the signature itself, not just the message)
  let tl4 := SolVote.voteTx aux (aux + 32) (aux + 128) (aux + 64)
    (aux + 256) 2 1 99 (aux + 96) 0 0 out buf w
  let w := VA.put_upd1Tx exp tl4
  let eq := vCmp out exp 281 w
  let w := report "vote-tx-agave"
    (if tl4 == 281 && eq == 1 then 1 else 0) eq

  -- T5: upd-switch (lockouts [(100,1),(101,2)], root Some 99, no
  -- timestamp, proof hash 0xBB*32 -- Agave fixture, discriminant 9)
  let w := CU.fill (aux + 384) 0xBB 32 w     -- switch proof hash
  let l5 := SolVote.updateDataSwitch (aux + 256) 2 1 99 (aux + 96) 0 0
    (aux + 384) out w
  let w := VA.put_updSwitch exp l5
  let eq := vCmp out exp 110 w
  let w := report "upd-switch" (if l5 == 110 && eq == 1 then 1 else 0) eq

  -- T6: vote-tx-31 (full 31-lockout tower, root Some 1969, timestamp
  -- Some 1700000000, as a complete signed transaction: 638 bytes ==
  -- Agave fixture incl. signature; the 434-byte instruction data makes
  -- the message carry a two-byte shortvec length)
  let w := fillTower (aux + 1024) 0 w
  let tl6 := SolVote.voteTx aux (aux + 32) (aux + 128) (aux + 64)
    (aux + 1024) 31 1 1969 (aux + 96) 1 1700000000 out buf w
  let w := VA.put_upd31Tx exp tl6
  let eq := vCmp out exp 638 w
  let sc := load8 out eq                     -- signature count == 1
  let ok := Ed.verify (aux + 192) (out + 65) 573 (out + 1) buf sc
  let b := load8 (out + 1) ok
  let w := store8 (out + 1) (b ^^^ 1) b      -- tamper one signature bit
  let ok2 := Ed.verify (aux + 192) (out + 65) 573 (out + 1) buf w
  let w := report "vote-tx-31"
    (if tl6 == 638 && sc == 1 && eq == 1 && ok == 1 && ok2 == 0
     then 1 else 0) ok2
  after w 0
