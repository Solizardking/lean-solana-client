/-! small I/O helpers for crypto tests and benchmarks -/
namespace CU
open LSC

def hexDigit (n : UInt64) : UInt64 := if n < 10 then 48 + n else 87 + n

partial def hexInto (dst src n w : UInt64) : UInt64 :=
  if n == 0 then w else
    let x := load8 src w
    let w := store8 dst (hexDigit (x >>> 4)) x
    let w := store8 (dst + 1) (hexDigit (x &&& 15)) w
    hexInto (dst + 2) (src + 1) (n - 1) w

/-- print `label` then the hex of n bytes at p, then newline -/
def printHex (label : String) (p n w : UInt64) : UInt64 :=
  let w := writeStr 1 label w
  let buf := globals w + 24576
  let w := hexInto buf p n w
  let w := store8 (buf + 2 * n) 10 w
  syscall6 1 1 buf (2 * n + 1) 0 0 0 w

partial def fill (p c n w : UInt64) : UInt64 :=
  if n == 0 then w else fill (p + 1) c (n - 1) (store8 p c w)
end CU

namespace CU
open LSC
/-! Arena reclaim for hot loops: the runtime is a bump arena (globals[0] = bump pointer) with
    no free. `arenaMark`/`arenaReset` rewind it around an operation whose heap results are dead
    afterwards (e.g. one signature verification returning a 0/1 flag). -/
def arenaMark (w : UInt64) : UInt64 := load64 (globals w) w
def arenaReset (m w : UInt64) : UInt64 := store64 (globals w) m w
end CU

namespace CU
open LSC
/-- read all of fd 0 into buf; returns byte count -/
partial def readAll (buf off w : UInt64) : UInt64 :=
  let n := syscall6 0 0 (buf + off) 1048576 0 0 0 w
  if n == 0 || n > 0x7fffffffffffffff then after n off else readAll buf (off + n) n

/-- 1 iff n bytes at a and b are equal (constant-time in the contents) -/
partial def ctEqAcc (a b n acc w : UInt64) : UInt64 :=
  if n == 0 then after w (if acc == 0 then 1 else 0) else
    let x := load8 a w
    let y := load8 b x
    ctEqAcc (a + 1) (b + 1) (n - 1) (acc ||| (x ^^^ y)) y
def ctEq (a b n w : UInt64) : UInt64 := ctEqAcc a b n 0 w

partial def copy (dst src n w : UInt64) : UInt64 :=
  if n >= 8 then
    let x := load64 src w
    copy (dst + 8) (src + 8) (n - 8) (store64 dst x x)
  else if n == 0 then w else
    let x := load8 src w
    copy (dst + 1) (src + 1) (n - 1) (store8 dst x x)

partial def zero (p n w : UInt64) : UInt64 :=
  if n >= 8 then zero (p + 8) (n - 8) (store64 p 0 w)
  else if n == 0 then w else zero (p + 1) (n - 1) (store8 p 0 w)

def mmap (sz w : UInt64) : UInt64 := syscall6 9 0 sz 3 0x22 0xFFFFFFFFFFFFFFFF 0 w
end CU

namespace CU
open LSC
def flipBit (p bit w : UInt64) : UInt64 :=
  let x := load8 p w
  store8 p (x ^^^ bit) x
end CU
