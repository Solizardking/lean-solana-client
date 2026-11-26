-- Two *identical* write syscalls (same fd, same literal). Both must happen, in order.
def lsc_main (w : UInt64) : UInt64 :=
  let w1 := writeStr 1 "tick\n" w
  let w2 := writeStr 1 "tick\n" w1
  let w3 := writeStr 1 "A\n" w2
  let w4 := writeStr 1 "B\n" w3
  after w4 0
