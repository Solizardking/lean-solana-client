/-! Property strengthening of tests/crypto/ed_strict.lean for the bug
    fixed in 0d5f9c0: plain cofactorless RFC 8032 verify accepts the
    identity forgery (A = R = identity, S = 0); verifyStrict must reject
    small-order A and small-order R.

    The existing test covers 1 forgery + small-order R against an honest
    key (via a Python/nacl fixture). This version is self-contained (no
    nacl): it sweeps the full cross product of the 8 known small-order
    encodings (the same list as scripts/ed_strict_bin.py) as A x R with
    S = 0 — verifyStrict must reject all 64 — and generates honest
    signatures in-Lean (deterministic PRNG seeds, varied message lengths)
    that verifyStrict must accept. -/

open LSC PP Ed in
/-- the 8 small-order encodings as 4 LE u64 words each, selected by idx*4+j -/
def smallWord (i : UInt64) : UInt64 :=
  if i == 0 then 1 else if i == 1 then 0 else if i == 2 then 0 else if i == 3 then 0 else
  if i == 4 then 0xffffffffffffffec else if i == 5 then 0xffffffffffffffff else
  if i == 6 then 0xffffffffffffffff else if i == 7 then 0x7fffffffffffffff else
  if i == 8 then 0 else if i == 9 then 0 else if i == 10 then 0 else if i == 11 then 0 else
  if i == 12 then 0 else if i == 13 then 0 else if i == 14 then 0 else
  if i == 15 then 0x8000000000000000 else
  if i == 16 then 0x4fd84d3d706a17c7 else if i == 17 then 0x0f67100d760b3cba else
  if i == 18 then 0xc6cc392cfa53202a else if i == 19 then 0x7a03ac9277fdc74e else
  if i == 20 then 0x4fd84d3d706a17c7 else if i == 21 then 0x0f67100d760b3cba else
  if i == 22 then 0xc6cc392cfa53202a else if i == 23 then 0xfa03ac9277fdc74e else
  if i == 24 then 0xb027b2c28f95e826 else if i == 25 then 0xf098eff289f4c345 else
  if i == 26 then 0x3933c6d305acdfd5 else if i == 27 then 0x05fc536d880238b1 else
  if i == 28 then 0xb027b2c28f95e826 else if i == 29 then 0xf098eff289f4c345 else
  if i == 30 then 0x3933c6d305acdfd5 else 0x85fc536d880238b1

open LSC PP Ed in
partial def putSmall (dst idx j w : UInt64) : UInt64 :=
  if j >= 4 then after w w else
    putSmall dst idx (j + 1) (store64 (dst + 8 * j) (smallWord (idx * 4 + j)) w)

open LSC PP Ed in
/-- cross product over idx = a*8 + r: A = small[a], R = small[r], S = 0;
    verifyStrict must reject all 64 -/
partial def sweepCross (pk sig msg buf idx bad w : UInt64) : UInt64 :=
  if idx >= 64 then after w bad else
    let w := putSmall pk (idx / 8) 0 w
    let w := putSmall sig (idx % 8) 0 w
    let w := CU.zero (sig + 32) 32 w          -- S = 0
    let v := verifyStrict pk msg 17 sig buf w
    sweepCross pk sig msg buf (idx + 1) (bad + (if v == 0 then 0 else 1)) v

open LSC PP Ed in
/-- honest signatures: PRNG seeds, message lengths 0..~200; strict+plain accept -/
partial def sweepHonest (seed pk sig msg buf k bad w : UInt64) : UInt64 :=
  if k >= 32 then after w bad else
    let s := seed ^^^ (seed <<< 13)
    let s := s ^^^ (s >>> 7)
    let s := s ^^^ (s <<< 17)
    let sd := msg + 512
    let w := store64 sd s w
    let w := store64 (sd + 8) (s ^^^ 0xA5A5A5A5A5A5A5A5) w
    let w := store64 (sd + 16) (s <<< 3) w
    let w := store64 (sd + 24) (s >>> 5) w
    let len := (s >>> 20) % 200
    let w := CU.fill msg 0x61 len w
    let w := publicKey sd pk w
    let w := sign sd pk msg len sig buf w
    let v1 := verifyStrict pk msg len sig buf w
    let v2 := verify pk msg len sig buf v1
    sweepHonest s pk sig msg buf (k + 1) (bad + (if v1 == 1 && v2 == 1 then 0 else 1)) v2

open LSC PP Ed in
def lsc_main (w : UInt64) : UInt64 :=
  let work := CU.mmap 1048576 w
  let pk := work
  let sig := work + 4096
  let msg := work + 8192
  let buf := work + 16384
  let w := CU.copy msg (strData "forged by nobody!") 17 w
  -- the documented forgery itself: plain accepts, strict rejects
  let w := putSmall pk 0 0 w
  let w := putSmall sig 0 0 w
  let w := CU.zero (sig + 32) 32 w
  let vp := verify pk msg 17 sig buf w
  let vs := verifyStrict pk msg 17 sig buf vp
  let bad0 := if vp == 1 && vs == 0 then 0 else 1
  let w := writeStr 1 (if bad0 == 0 then "PASS " else "FAIL ") vs
  let w := writeStr 1 "ed25519 identity forgery: plain accepts, verifyStrict rejects\n" w
  let bad1 := sweepCross pk sig msg buf 0 0 w
  let w := writeStr 1 (if bad1 == 0 then "PASS " else "FAIL ") bad1
  let w := writeStr 1 "ed25519 verifyStrict small-order A x R sweep (64/64 rejected) bad=" w
  let w := printU64 bad1 w
  let w := writeStr 1 "\n" w
  let bad2 := sweepHonest 0x9E3779B97F4A7C15 pk sig msg buf 0 0 w
  let w := writeStr 1 (if bad2 == 0 then "PASS " else "FAIL ") bad2
  let w := writeStr 1 "ed25519 verifyStrict honest signatures sweep (32/32 accepted) bad=" w
  let w := printU64 bad2 w
  let w := writeStr 1 "\n" w
  let total := bad0 + bad1 + bad2
  let w := writeStr 1 "props_edstrict total_bad=" w
  let w := printU64 total w
  let w := writeStr 1 "\n" w
  after w (if total == 0 then 0 else 1)
