/-! lsc runtime, written in Lean on top of intrinsics.
    globals[0] = bump pointer of a 16 GiB MAP_NORESERVE arena. No RC, no GC, no free. -/
namespace LscRt
open LSC

def alloc (sz : UInt64) : UInt64 :=
  let g := globals sz
  let p := load64 g sz
  let n := (sz + 15) &&& (~~~ (15 : UInt64))
  after (store64 g (p + n) p) p

def start (w : UInt64) : UInt64 :=
  -- mmap(NULL, 16GiB, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0)
  let heap := syscall6 9 0 ((1 : UInt64) <<< 34) 3 0x4022 0xFFFFFFFFFFFFFFFF 0 w
  let w1 := store64 (globals heap) heap heap
  let r := lsc_main w1
  syscall6 231 (r &&& 255) 0 0 0 0 0 r   -- exit_group
end LscRt
