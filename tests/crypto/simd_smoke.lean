/-! SIMD smoke test: CPUID feature detection + one exercise of each new intrinsic family.
    Prints the feature bitmask and values the runner checks:
      feats=<n>, sha=, ifma=, vaes= flags, zadd=14 (7+7 in zmm lanes),
      madd52=4503599627370495 (acc = lo52((2^52-1)*2) + hi52((2^52-1)*2) = (2^52-2) + 1,
      the two parts kept in one accumulator here just to prove both instructions fire). -/
open LSC PP CU in
def lsc_main (w : UInt64) : UInt64 :=
  let f := Cpu.features w
  let w := writeStr 1 "feats=" f
  let w := printU64 f w
  let s := Cpu.hasSha w
  let w := writeStr 1 "\nsha=" s
  let w := printU64 s w
  let s := Cpu.hasIfma w
  let w := writeStr 1 " ifma=" s
  let w := printU64 s w
  let s := Cpu.hasVaes w
  let w := writeStr 1 " vaes=" s
  let w := printU64 s w
  -- EVEX exercise: broadcast 7 into zmm1, add zmm1+zmm1 -> zmm2, store lane0
  let sc := globals w + 53248
  let w := store64 sc 7 w
  let w := vbcast64z 1 sc w
  let w := vadd64z 2 1 1 w
  let w := vstore512 2 sc w
  let x := load64 sc w
  let w := writeStr 1 "\nzadd=" x
  let w := printU64 x w
  -- IFMA: acc(zmm3)=0; a(zmm4) lanes = 2^52-1; b(zmm5) lanes = 2
  let w := store64 sc 0xFFFFFFFFFFFFF w
  let w := vbcast64z 4 sc w
  let w := store64 sc 2 w
  let w := vbcast64z 5 sc w
  let w := vxorz 3 3 3 w
  let w := vmadd52lo 3 4 5 w
  let w := vmadd52hi 3 4 5 w
  let w := vstore512 3 sc w
  let y := load64 sc w
  let w := writeStr 1 "\nmadd52=" y
  let w := printU64 y w
  let w := writeStr 1 "\n" w
  after w 0
