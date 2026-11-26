-- result of the first write is discarded: Lean would DCE it. Must be rejected.
def lsc_main (w : UInt64) : UInt64 :=
  let _ := writeStr 1 "dropped?\n" w
  let w2 := writeStr 1 "kept\n" w
  after w2 0
