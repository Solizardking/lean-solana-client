-- two identical effects consume the same token: CSE-able and unordered. Must be rejected.
def lsc_main (w : UInt64) : UInt64 :=
  let a := writeStr 1 "tick\n" w
  let b := writeStr 1 "tick\n" w
  after a (after b 0)
