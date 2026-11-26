-- token routed through a pure user function that ignores it: inlining would drop the dependency.
def ignore (_t x : UInt64) : UInt64 := x + 1
def lsc_main (w : UInt64) : UInt64 :=
  let w1 := writeStr 1 "first\n" w
  let t := ignore w1 5
  let w2 := writeStr 1 "second\n" t
  after w2 0
