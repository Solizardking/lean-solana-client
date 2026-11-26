import Ipc
namespace B
def nowNs : IO UInt64 := do
  let ts := Sys.scratch 16
  let p := Unsafe.addr ts
  let _ ← Sys.syscall 228 1 (p + 24) 0 0 0 0
  let sec ← Mem.load64 (p + 24)
  let nsec ← Mem.load64 (p + 32)
  return sec * 1000000000 + nsec
end B
namespace B
/-- harness only: pin the calling process to one CPU (sched_setaffinity), same CPUs as our harness (2 and 4) -/
def pin (cpu : UInt64) : IO Unit := do
  let m := Sys.scratch 8
  let p := Unsafe.addr m
  Mem.store64 (p + 24) ((1 : UInt64) <<< cpu)
  let _ ← Sys.syscall 203 0 8 (p + 24) 0 0 0
  pure ()
end B
