open PP
-- stream-only harness for profiling
def lsc_main (w : UInt64) : UInt64 :=
  let w1 := runStream "stream 10M busy-poll       " 0 0 10000000 w
  after w1 0
