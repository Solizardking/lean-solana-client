-- the else-branch returns the stale token: the write would be floated into the then-branch.
def lsc_main (w : UInt64) : UInt64 :=
  let w1 := writeStr 1 "always?\n" w
  if w == 7 then after w1 1 else w
