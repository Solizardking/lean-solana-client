open PP


def lsc_main (w : UInt64) : UInt64 :=
  let n : UInt64 := 1000000
  let w1 := writeStr 1 "lsc phase0 futex-ring spike (pure Lean, own backend, no libc)\n" w
  let w2 := runPing "pingpong busy-poll        " 0 0 n w1
  let w3 := runPing "pingpong futex (spin=0)   " 0 1 n w2
  let w4 := runPing "pingpong hybrid (spin=4k) " 4096 1 n w3
  let w5 := runStream "stream 10M busy-poll       " 0 0 10000000 w4
  let w6 := runStream "stream 10M futex (spin=0)  " 0 1 10000000 w5
  let w7 := runStream "stream 10M hybrid (spin=4k)" 4096 1 10000000 w6
  after w7 0
