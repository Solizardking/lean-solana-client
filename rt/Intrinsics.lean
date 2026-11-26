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
/-- address of the 64 KiB static globals area -/
@[extern "lsc_globals"] opaque globals (w : UInt64) : UInt64
/-- write(fd, s.utf8, s.utf8ByteSize) -/
@[never_extract, extern "lsc_write_str"] opaque writeStr (fd : UInt64) (s : @& String) (w : UInt64) : UInt64
end LSC
open LSC
