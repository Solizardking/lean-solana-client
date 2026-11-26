/-! Live-demo I/O helpers: read a config block from stdin, buffered decimal/strings to one write(2). -/
namespace Live
open LSC

partial def rdAll (buf off w : UInt64) : UInt64 :=
  let n := syscall6 0 0 (buf + off) 65536 0 0 0 w
  if n == 0 || n > 0x7fffffffffffffff then after n off else rdAll buf (off + n) n

/-- append decimal `n` at `buf+pos`; returns the new position -/
partial def putU (buf pos n w : UInt64) : UInt64 :=
  if n < 10 then after (store8 (buf + pos) (48 + n) w) (pos + 1) else
    let p := putU buf pos (n / 10) w
    after (store8 (buf + p) (48 + n % 10) p) (p + 1)

def putC (buf pos c w : UInt64) : UInt64 := after (store8 (buf + pos) c w) (pos + 1)

partial def cpy (dst src n w : UInt64) : UInt64 :=
  if n == 0 then w else
    let x := load8 src w
    cpy (dst + 1) (src + 1) (n - 1) (store8 dst x x)

def putS (buf pos : UInt64) (s : @& String) (w : UInt64) : UInt64 :=
  let l := strLen s
  after (cpy (buf + pos) (strData s) l w) (pos + l)

def hexD (n : UInt64) : UInt64 := if n < 10 then 48 + n else 87 + n

partial def putHex (buf pos src n w : UInt64) : UInt64 :=
  if n == 0 then after w pos else
    let x := load8 src w
    let p := putC buf pos (hexD (x >>> 4)) x
    let p := putC buf p (hexD (x &&& 15)) p
    putHex buf p (src + 1) (n - 1) p

def flush (buf pos w : UInt64) : UInt64 := syscall6 1 1 buf pos 0 0 0 w

end Live
