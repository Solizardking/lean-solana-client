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
/-- fresh ByteArray of size n (contents unspecified) -/
@[never_extract, extern "lsc_bytes_alloc"] opaque bytesAlloc (n w : UInt64) : ByteArray
/-- address of the 64 KiB static globals area -/
@[extern "lsc_globals"] opaque globals (w : UInt64) : UInt64
/-- write(fd, s.utf8, s.utf8ByteSize) -/
@[never_extract, extern "lsc_write_str"] opaque writeStr (fd : UInt64) (s : @& String) (w : UInt64) : UInt64
end LSC
open LSC
