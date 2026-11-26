partial def sumTo (i acc : UInt64) : UInt64 := if i == 0 then acc else sumTo (i - 1) (acc + i)
structure P where
  x : UInt64
  y : UInt64
def mk (a : UInt64) : P := ⟨a, a*2⟩
def useP (a : UInt64) : UInt64 := let p := mk a; p.x + p.y
def lsc_main (w : UInt64) : UInt64 :=
  let w := writeStr 1 "hello from Lean IR -> x86-64, no libc\n" w
  let s := sumTo 10 0          -- 55
  after w (s + useP 5 - 70 + 42 - 0)   -- 55 + 15 - 70 + 42 = 42
