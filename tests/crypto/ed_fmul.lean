/-! fmulV (AVX-512-IFMA) vs fmulSc (scalar) consistency: xorshift-PRNG field elements with
    limbs < 2^51 (plus a small headroom term, as fcarry outputs have), 4000 multiplications
    and 1000 squarings; the two paths must agree limb-for-limb (both end in the same
    carry-chain shape). Prints mismatch counts; the runner requires 0. -/
open LSC PP CU Ed in
partial def loop (s : UInt64) (a b : Fe) (n bad w : UInt64) : UInt64 × UInt64 :=
  if n == 0 then (bad, w) else
    let s := s ^^^ (s <<< 13)
    let s := s ^^^ (s >>> 7)
    let s := s ^^^ (s <<< 17)
    let a : Fe := ⟨s &&& M51, (s >>> 11) &&& M51, (s >>> 23) &&& M51, (s >>> 37) &&& M51, ((s >>> 49) &&& M51) + (n &&& 1023)⟩
    let s2 := s ^^^ (s <<< 13)
    let s2 := s2 ^^^ (s2 >>> 7)
    let s2 := s2 ^^^ (s2 <<< 17)
    let b : Fe := ⟨s2 &&& M51, (s2 >>> 11) &&& M51, (s2 >>> 23) &&& M51, (s2 >>> 37) &&& M51, (s2 >>> 49) &&& M51⟩
    let x := fmulSc a b
    let (y, w) := fmulV w a b
    let eq := if x.l0 == y.l0 && x.l1 == y.l1 && x.l2 == y.l2 && x.l3 == y.l3 && x.l4 == y.l4 then 0 else 1
    let x2 := fmulSc a a
    let (y2, w) := fmulV w a a
    let eq2 := if x2.l0 == y2.l0 && x2.l1 == y2.l1 && x2.l2 == y2.l2 && x2.l3 == y2.l3 && x2.l4 == y2.l4 then 0 else 1
    loop s2 a b (n - 1) (bad + eq + eq2) w

open LSC PP CU Ed in
def lsc_main (w : UInt64) : UInt64 :=
  let (bad, w) := loop 0x9E3779B97F4A7C15 feOne feOne 2000 0 w
  let w := writeStr 1 "fmulV mismatches=" w
  let w := printU64 bad w
  let w := writeStr 1 "\n" w
  after w 0
