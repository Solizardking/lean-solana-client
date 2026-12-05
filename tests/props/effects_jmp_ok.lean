/-! Positive regression for the effect-checker join-point token fix in
    59539e6 ("jmp token fix in checker"): the checker changed from strict
    `dA != st.last` equality to `tokOk`, which accepts a jump to a join
    point whose effect token arrives via the join point's context
    (control dependency). Programs whose effect flows through an
    if/else join must be ACCEPTED and must run every write, in order.
    Expected stdout: A, B, C, A, C (see run_props.sh). -/
def lsc_main (w : UInt64) : UInt64 :=
  let w1 := writeStr 1 "A\n" w
  let w2 := if w == 7 then w1 else writeStr 1 "B\n" w1
  let w3 := writeStr 1 "C\n" w2
  let w4 := if w == 7 then writeStr 1 "B\n" w3 else w3
  let w5 := writeStr 1 "C\n" w4
  after w5 0
