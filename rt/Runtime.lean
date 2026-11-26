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

/-! ## Arrays (Array α: 8-byte boxed slots; ByteArray: 1-byte slots)

No RC means we can never know a buffer is unshared, so updates use Baker's *rerooting*
persistent arrays: the newest version owns the buffer (`Arr`); an older version becomes a
`Diff` ("like `next`, but slot `idx` = `val`"). Linear use is O(1) per get/set/push and old
versions stay correct (a read of an old version reroots the buffer to it).

  handle (48 B): [0] hdr  [8] size  [16] kind (0 Arr | 1 Diff)  [24] buf | next  [32] idx  [40] val
  buffer:        [0] cap  [8..] slots
-/

def HDR_ARR : UInt64 := 0xF600000000000001

def ldE (es a t : UInt64) : UInt64 := if es == 1 then load8 a t else load64 a t
def stE (es a v t : UInt64) : UInt64 := if es == 1 then store8 a v t else store64 a v t

def newArr (sz buf t : UInt64) : UInt64 :=
  let h := alloc (after t 48)
  let t := store64 h HDR_ARR h
  let t := store64 (h + 8) sz t
  let t := store64 (h + 16) 0 t
  let t := store64 (h + 24) buf t
  after t h

/-- turn `h` into `Diff(next := h2, idx := i, val := v)` -/
def toDiff (h h2 i v t : UInt64) : UInt64 :=
  let t := store64 (h + 16) 1 t
  let t := store64 (h + 24) h2 t
  let t := store64 (h + 32) i t
  store64 (h + 40) v t

/-- make `h` the buffer owner (Arr). Returns a token. -/
partial def reroot (es h t : UInt64) : UInt64 :=
  let k := load64 (h + 16) t
  if k == 0 then k else
    let n := load64 (h + 24) k
    let t := reroot es n n
    let buf := load64 (n + 24) t
    let i := load64 (h + 32) buf
    let v := load64 (h + 40) i
    let a := buf + 8 + es * i
    let old := ldE es a v
    let t := stE es a v old
    let t := store64 (h + 16) 0 t
    let t := store64 (h + 24) buf t
    toDiff n h i old t

def arrMk (es cap : UInt64) : UInt64 :=
  let c := if cap == 0 then 8 else cap
  let buf := alloc (8 + es * c)
  let t := store64 buf c buf
  newArr 0 buf t

def arrSize (h : UInt64) : UInt64 := load64 (h + 8) h

def arrGet (es h i : UInt64) : UInt64 :=
  let t := reroot es h h
  let buf := load64 (h + 24) t
  ldE es (buf + 8 + es * i) buf

def arrGetD (es h i d : UInt64) : UInt64 :=
  let sz := load64 (h + 8) h
  if i < sz then arrGet es h (after sz i) else after sz d

def arrSet (es h i v : UInt64) : UInt64 :=
  let sz := load64 (h + 8) h
  if i < sz then
    let t := reroot es h sz
    let buf := load64 (h + 24) t
    let a := buf + 8 + es * i
    let old := ldE es a buf
    let t := stE es a v old
    let h2 := newArr sz buf t
    let t := toDiff h h2 i old h2
    after t h2
  else after sz h

partial def copyE (es src dst i n t : UInt64) : UInt64 :=
  if i == n then t else
    let x := ldE es (src + 8 + es * i) t
    let t := stE es (dst + 8 + es * i) x x
    copyE es src dst (i + 1) n t

def arrPush (es h v : UInt64) : UInt64 :=
  let t := reroot es h h
  let sz := load64 (h + 8) t
  let buf := load64 (h + 24) sz
  let cap := load64 buf buf
  if sz < cap then
    let a := buf + 8 + es * sz
    let old := ldE es a cap
    let t := stE es a v old
    let h2 := newArr (sz + 1) buf t
    let t := toDiff h h2 sz old h2
    after t h2
  else
    let ncap := cap * 2 + 8
    let nb := alloc (after cap (8 + es * ncap))
    let t := store64 nb ncap nb
    let t := copyE es buf nb 0 sz t
    let t := stE es (nb + 8 + es * sz) v t
    newArr (sz + 1) nb t

def arrPop (es h : UInt64) : UInt64 :=
  let sz := load64 (h + 8) h
  if sz == 0 then after sz h else
    let t := reroot es h sz
    let buf := load64 (h + 24) t
    let old := ldE es (buf + 8 + es * (sz - 1)) buf
    let h2 := newArr (sz - 1) buf old
    let t := toDiff h h2 (sz - 1) old h2
    after t h2

def bytesPtr (h t : UInt64) : UInt64 :=
  let t := reroot 1 h t
  let buf := load64 (h + 24) t
  buf + 8

def bytesAlloc (n t : UInt64) : UInt64 :=
  let c := if n == 0 then 8 else n
  let buf := alloc (after t (8 + c))
  let t := store64 buf c buf
  newArr n buf t
end LscRt
