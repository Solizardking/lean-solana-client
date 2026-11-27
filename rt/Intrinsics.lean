/-! lsc compiler intrinsics. Each is lowered by the backend directly to machine instructions.
    Convention: the last `w` argument is a sequencing token; effectful results must be threaded
    into later effects (or through `LSC.after`) so Lean's optimizer cannot drop/reorder them. -/
namespace LSC
@[never_extract, extern "lsc_syscall6"] opaque syscall6 (n a1 a2 a3 a4 a5 a6 w : UInt64) : UInt64
@[never_extract, extern "lsc_load8"] opaque load8  (addr w : UInt64) : UInt64
@[never_extract, extern "lsc_load16"] opaque load16 (addr w : UInt64) : UInt64
@[never_extract, extern "lsc_load32"] opaque load32 (addr w : UInt64) : UInt64
@[never_extract, extern "lsc_load64"] opaque load64 (addr w : UInt64) : UInt64
@[never_extract, extern "lsc_store8"] opaque store8  (addr v w : UInt64) : UInt64
@[never_extract, extern "lsc_store16"] opaque store16 (addr v w : UInt64) : UInt64
@[never_extract, extern "lsc_store32"] opaque store32 (addr v w : UInt64) : UInt64
@[never_extract, extern "lsc_store64"] opaque store64 (addr v w : UInt64) : UInt64
/-- lock xadd: returns old value -/
@[never_extract, extern "lsc_xadd64"] opaque xadd64 (addr v w : UInt64) : UInt64
/-- xchg (implicitly locked): returns old value -/
@[never_extract, extern "lsc_xchg64"] opaque xchg64 (addr v w : UInt64) : UInt64
/-- lock cmpxchg: returns old value (success iff old == expected) -/
@[never_extract, extern "lsc_cas64"] opaque cas64 (addr expected new w : UInt64) : UInt64
@[never_extract, extern "lsc_mfence"] opaque mfence (w : UInt64) : UInt64
@[never_extract, extern "lsc_pause"] opaque pause (w : UInt64) : UInt64
/-- lfence; rdtsc -/
@[never_extract, extern "lsc_rdtsc"] opaque rdtsc (w : UInt64) : UInt64
/-- futex(addr, FUTEX_WAIT, expected, NULL) — shared (non-private) futex -/
@[never_extract, extern "lsc_futex_wait"] opaque futexWait (addr expected w : UInt64) : UInt64
/-- futex(addr, FUTEX_WAKE, n) -/
@[never_extract, extern "lsc_futex_wake"] opaque futexWake (addr n w : UInt64) : UInt64
/-- returns `v`, but only after `w` has been computed -/
@[extern "lsc_after"] opaque after (w v : UInt64) : UInt64
/-- identity on `b`, with a data dependency on token `w` -/
@[extern "lsc_after_bytes"] opaque afterBytes (w : UInt64) (b : ByteArray) : ByteArray
-- pure bit/arith intrinsics (single instructions)
@[extern "lsc_bswap32"] opaque bswap32 (x : UInt32) : UInt32
@[extern "lsc_bswap64"] opaque bswap64 (x : UInt64) : UInt64
@[extern "lsc_rotr32"] opaque rotr32 (x n : UInt32) : UInt32
@[extern "lsc_rotr64"] opaque rotr64 (x n : UInt64) : UInt64
/-- high 64 bits of the unsigned 128-bit product -/
@[extern "lsc_mul_hi"] opaque mulHi (a b : UInt64) : UInt64
/-- address / byte length of a string literal's UTF-8 data (immutable) -/
@[extern "lsc_str_data"] opaque strData (s : @& String) : UInt64
@[extern "lsc_str_len"] opaque strLen (s : @& String) : UInt64
/-- raw data pointer of a ByteArray (reroots its version tree, hence effectful) -/
@[never_extract, extern "lsc_bytes_ptr"] opaque bytesPtr (b : @& ByteArray) (w : UInt64) : UInt64
/-! Vector intrinsics (AVX2; `*128` = SSE-width VEX.128). Operands `d a b` name vector
    registers v0..v15 and must be literals. Vector registers are machine state, so every op is
    token-threaded. `vandn d a b` = (~a) & b. `vadd32m d a addr` = a + [addr] (lane-wise u32). -/
@[never_extract, extern "lsc_vload"] opaque vload (d addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vstore"] opaque vstore (s addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vload128"] opaque vload128 (d addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vstore128"] opaque vstore128 (s addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vbcast32"] opaque vbcast32 (d addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vadd32"] opaque vadd32 (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vadd64"] opaque vadd64 (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vadd32m"] opaque vadd32m (d a addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vxor"] opaque vxor (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vand"] opaque vand (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vor"] opaque vor (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vandn"] opaque vandn (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vshufb"] opaque vshufb (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vsrl32"] opaque vsrl32 (d a n w : UInt64) : UInt64
@[never_extract, extern "lsc_vsll32"] opaque vsll32 (d a n w : UInt64) : UInt64
@[never_extract, extern "lsc_vsrl64"] opaque vsrl64 (d a n w : UInt64) : UInt64
@[never_extract, extern "lsc_vsll64"] opaque vsll64 (d a n w : UInt64) : UInt64
/-! AES-NI / PCLMULQDQ (VEX.128). `vaesenc d a b`: d := AESENC(state a, round key b);
    `vaesencm d a addr` takes the round key from memory; `vxor128m d a addr` = a ^ [addr] (128-bit);
    `vclmul d a b imm` = vpclmulqdq (imm literal: bit0 picks a's qword, bit4 picks b's). -/
@[never_extract, extern "lsc_vaesenc"] opaque vaesenc (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vaesenclast"] opaque vaesenclast (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vaesencm"] opaque vaesencm (d a addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vaesenclastm"] opaque vaesenclastm (d a addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vxor128m"] opaque vxor128m (d a addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vclmul"] opaque vclmul (d a b imm w : UInt64) : UInt64
/-! CPU feature detection. `cpuidA/B/C/D leaf subleaf w` run CPUID and return EAX/EBX/ECX/EDX
    (the codegen wrapper preserves rbx/rcx/rdx around the instruction). `xgetbv i w` returns
    XCR0 (edx:eax combined) for OS vector-state checks. -/
@[never_extract, extern "lsc_cpuid_a"] opaque cpuidA (leaf subleaf w : UInt64) : UInt64
@[never_extract, extern "lsc_cpuid_b"] opaque cpuidB (leaf subleaf w : UInt64) : UInt64
@[never_extract, extern "lsc_cpuid_c"] opaque cpuidC (leaf subleaf w : UInt64) : UInt64
@[never_extract, extern "lsc_cpuid_d"] opaque cpuidD (leaf subleaf w : UInt64) : UInt64
@[never_extract, extern "lsc_xgetbv"] opaque xgetbv (i w : UInt64) : UInt64
/-! 128-bit (xmm) VEX forms of the lane ops, for the SHA-NI message schedule and state
    shuffles. Same operand convention as the 256-bit ops. `vshufd d a imm` = pshufd;
    `vpalignr d a b imm` (imm literal). -/
@[never_extract, extern "lsc_vadd32x"] opaque vadd32x (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vadd32xm"] opaque vadd32xm (d a addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vshufbx"] opaque vshufbx (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vsrl32x"] opaque vsrl32x (d a n w : UInt64) : UInt64
@[never_extract, extern "lsc_vsll32x"] opaque vsll32x (d a n w : UInt64) : UInt64
@[never_extract, extern "lsc_vshufd"] opaque vshufd (d a imm w : UInt64) : UInt64
@[never_extract, extern "lsc_vpalignr"] opaque vpalignr (d a b imm w : UInt64) : UInt64
@[never_extract, extern "lsc_vunpacklo64"] opaque vunpacklo64 (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vunpackhi64"] opaque vunpackhi64 (d a b w : UInt64) : UInt64
/-! VAES / VPCLMULQDQ at 256-bit width (VEX forms; two AES blocks per op). -/
@[never_extract, extern "lsc_vaesenc256"] opaque vaesenc256 (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vaesenclast256"] opaque vaesenclast256 (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vaesenc256m"] opaque vaesenc256m (d a addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vaesenclast256m"] opaque vaesenclast256m (d a addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vclmul256"] opaque vclmul256 (d a b imm w : UInt64) : UInt64
/-! AVX-512 (EVEX, zmm) intrinsics. Register operands name zmm0..zmm31 and must be literals.
    `v*512` are the 512-bit lane ops; `vbcast32z/vbcast64z d addr` broadcast one dword/qword
    from memory to all lanes; `vmadd52lo/hi d a b` : d := d + madd52(a, b) (AVX512-IFMA);
    `vaesencz/vaesenclastz` are the VAES zmm forms (4 blocks per op); `vclmulz` the
    VPCLMULQDQ zmm form. -/
@[never_extract, extern "lsc_vload512"] opaque vload512 (d addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vstore512"] opaque vstore512 (s addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vbcast32z"] opaque vbcast32z (d addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vbcast64z"] opaque vbcast64z (d addr w : UInt64) : UInt64
@[never_extract, extern "lsc_vadd32z"] opaque vadd32z (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vadd64z"] opaque vadd64z (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vsub64z"] opaque vsub64z (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vxorz"] opaque vxorz (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vandz"] opaque vandz (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vorz"] opaque vorz (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vandnz"] opaque vandnz (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vshufbz"] opaque vshufbz (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vpermq"] opaque vpermq (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vsrl32z"] opaque vsrl32z (d a n w : UInt64) : UInt64
@[never_extract, extern "lsc_vsll32z"] opaque vsll32z (d a n w : UInt64) : UInt64
@[never_extract, extern "lsc_vsrl64z"] opaque vsrl64z (d a n w : UInt64) : UInt64
@[never_extract, extern "lsc_vsll64z"] opaque vsll64z (d a n w : UInt64) : UInt64
@[never_extract, extern "lsc_vmadd52lo"] opaque vmadd52lo (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vmadd52hi"] opaque vmadd52hi (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vaesencz"] opaque vaesencz (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vaesenclastz"] opaque vaesenclastz (d a b w : UInt64) : UInt64
@[never_extract, extern "lsc_vclmulz"] opaque vclmulz (d a b imm w : UInt64) : UInt64
/-! SHA-NI (xmm). Register contract (verified against the Intel SDM semantics and a C
    intrinsics reference): the caller loads the message dword group (W+K) into v0 first.
    `sha256rnds2 d a w` emits SHA256RNDS2 with destination register d and source a: d must
    hold the (C,D,G,H) pack (lanes [H,G,D,C]), a the (A,B,E,F) pack (lanes [F,E,B,A]); the
    updated (A,B,E,F) pack is written back into d. `sha256msg1 d a`: d := msg1(d, a);
    `sha256msg2 d a`: d := msg2(d, a); the `*m` forms take the source from memory. -/
@[never_extract, extern "lsc_sha256rnds2"] opaque sha256rnds2 (d a w : UInt64) : UInt64
@[never_extract, extern "lsc_sha256rnds2m"] opaque sha256rnds2m (d addr w : UInt64) : UInt64
@[never_extract, extern "lsc_sha256msg1"] opaque sha256msg1 (d a w : UInt64) : UInt64
@[never_extract, extern "lsc_sha256msg2"] opaque sha256msg2 (d a w : UInt64) : UInt64
@[never_extract, extern "lsc_sha256msg2m"] opaque sha256msg2m (d addr w : UInt64) : UInt64
/-- fresh ByteArray of size n (contents unspecified) -/
@[never_extract, extern "lsc_bytes_alloc"] opaque bytesAlloc (n w : UInt64) : ByteArray
/-- address of the 64 KiB static globals area -/
@[extern "lsc_globals"] opaque globals (w : UInt64) : UInt64
/-- write(fd, s.utf8, s.utf8ByteSize) -/
@[never_extract, extern "lsc_write_str"] opaque writeStr (fd : UInt64) (s : @& String) (w : UInt64) : UInt64
end LSC
open LSC

/-! Runtime CPU feature detection (CPUID + XGETBV), computed once and cached in the static
    globals area at offset 49152 (bit 63 of the cached word is the "computed" marker).
    Feature bit assignments (the `F_*` constants below):
      0 AES-NI · 1 PCLMULQDQ · 2 AVX (usable: OSXSAVE + XCR0 xmm/ymm) · 3 AVX2 · 4 SHA-NI
      5 AVX512F · 6 AVX512DQ · 7 AVX512-IFMA · 8 AVX512-BW · 9 AVX512-VL · 10 VAES
      11 VPCLMULQDQ · 12 AVX512-VBMI · 13 AVX512-VBMI2 · 14 AVX512-VNNI · 15 AVX512-BF16
    AVX-512 bits are only set when XCR0[7:5,2:1] (opmask, ZMM_Hi256, Hi16_ZMM, YMM, XMM)
    are all enabled by the OS, so a zmm instruction is never executed where it would #UD. -/
namespace Cpu
open LSC

def F_AES : UInt64 := 1
def F_PCLMUL : UInt64 := 2
def F_AVX : UInt64 := 4
def F_AVX2 : UInt64 := 8
def F_SHA : UInt64 := 16
def F_512F : UInt64 := 32
def F_512DQ : UInt64 := 64
def F_IFMA : UInt64 := 128
def F_512BW : UInt64 := 256
def F_512VL : UInt64 := 512
def F_VAES : UInt64 := 1024
def F_VPCLMUL : UInt64 := 2048
def F_VBMI : UInt64 := 4096
def F_VBMI2 : UInt64 := 8192
def F_VNNI : UInt64 := 16384
def F_BF16 : UInt64 := 32768

/-- raw detection (uncached); the token chains the CPUID calls in order -/
def detect (w : UInt64) : UInt64 :=
  let maxLeaf := cpuidA 0 0 w
  let c1 := cpuidC 1 0 maxLeaf
  let xcr := xgetbv 0 c1
  let osAvx : Bool := (c1 >>> 27) &&& 1 == 1 && (xcr &&& 6) == 6
  let os512 : Bool := osAvx && (xcr &&& 0xE0) == 0xE0
  let f0 : UInt64 :=
    (if (c1 >>> 25) &&& 1 == 1 then F_AES else 0) |||
    (if (c1 >>> 1) &&& 1 == 1 then F_PCLMUL else 0) |||
    (if osAvx && (c1 >>> 28) &&& 1 == 1 then F_AVX else 0)
  if maxLeaf < 7 then f0 else
    let b7 := cpuidB 7 0 xcr
    let c7 := cpuidC 7 0 b7
    let a71 := cpuidA 7 1 c7
    let avx2 : UInt64 := if osAvx && (b7 >>> 5) &&& 1 == 1 then F_AVX2 else 0
    let sha : UInt64 := if (b7 >>> 29) &&& 1 == 1 then F_SHA else 0
    let f512 : UInt64 := if os512 then
        (if (b7 >>> 16) &&& 1 == 1 then F_512F else 0) |||
        (if (b7 >>> 17) &&& 1 == 1 then F_512DQ else 0) |||
        (if (b7 >>> 21) &&& 1 == 1 then F_IFMA else 0) |||
        (if (b7 >>> 30) &&& 1 == 1 then F_512BW else 0) |||
        (if (b7 >>> 31) &&& 1 == 1 then F_512VL else 0) |||
        (if (c7 >>> 1) &&& 1 == 1 then F_VBMI else 0) |||
        (if (c7 >>> 6) &&& 1 == 1 then F_VBMI2 else 0) |||
        (if (c7 >>> 11) &&& 1 == 1 then F_VNNI else 0)
      else 0
    let vaes : UInt64 := if osAvx && (c7 >>> 9) &&& 1 == 1 then F_VAES else 0
    let vcl : UInt64 := if osAvx && (c7 >>> 10) &&& 1 == 1 then F_VPCLMUL else 0
    let bf16 : UInt64 := if os512 && (a71 >>> 5) &&& 1 == 1 then F_BF16 else 0
    f0 ||| avx2 ||| sha ||| f512 ||| vaes ||| vcl ||| bf16

/-- feature bitmask, computed on first call and cached in globals -/
def features (w : UInt64) : UInt64 :=
  let g := globals w + 49152
  let c := load64 g w
  if c >>> 63 == 1 then c &&& 0x7fffffffffffffff else
    let f := detect c
    let w2 := store64 g (f ||| ((1 : UInt64) <<< 63)) f
    after w2 f

def has (feat w : UInt64) : Bool := features w &&& feat == feat

/-- 1 if the SHA-NI path may run (feature present) -/
def hasSha (w : UInt64) : UInt64 := if has F_SHA w then 1 else 0
/-- 1 if AVX-512 + IFMA may run -/
def hasIfma (w : UInt64) : UInt64 := if has (F_512F ||| F_IFMA) w then 1 else 0
/-- 1 if VAES (ymm or zmm forms) may run -/
def hasVaes (w : UInt64) : UInt64 := if has F_VAES w then 1 else 0
end Cpu
