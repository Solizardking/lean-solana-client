/-! Negative regression (companion to effects_jmp_ok.lean, same shape as
    tests/effects/bad_stale_branch.lean): the final result returns the
    pre-effect token, so the write's result is unused on that path and
    Lean could drop it. The effect checker must REJECT this build.
    run_props.sh asserts that `lsc build` fails on this file. -/
def lsc_main (w : UInt64) : UInt64 :=
  let w1 := writeStr 1 "A\n" w
  if w == 7 then after w1 1 else w
