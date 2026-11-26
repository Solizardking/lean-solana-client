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
