-- tests/solana/tower_vectors.lean -- correctness anchors for the Tower
-- (prog/solana/tower.lean). Expected tower blocks and decision codes are
-- computed by an independent Python implementation of the PHASE5-VOTING.md
-- rules (scripts/gen_tower_expected.py) against the raw 528-byte block
-- layout, so the whole block is compared byte for byte.
-- Prints one PASS/FAIL line per test; tests/run_tower.sh greps them.

open PP

def report (name : String) (ok w : UInt64) : UInt64 :=
  if ok == 1 then
    let w := writeStr 1 "PASS " w
    let w := writeStr 1 name w
    writeStr 1 "\n" w
  else
    let w := writeStr 1 "FAIL " w
    let w := writeStr 1 name w
    writeStr 1 "\n" w

partial def vCmp (a b n w : UInt64) : UInt64 :=
  if n == 0 then 1
  else
    let x := load8 a w
    let y := load8 b x
    if x == y then vCmp (a + 1) (b + 1) (n - 1) y else 0

/-- record every slot in [s, e]; returns the last record's code -/
partial def recordRange (T s e w : UInt64) : UInt64 :=
  if s > e then w
  else recordRange T (s + 1) e (SolTower.record T s w)

def lsc_main (w : UInt64) : UInt64 :=
  let auxB := bytesAlloc 65536 w
  let aux := bytesPtr auxB w
  let T := aux                    -- main tower block (528 B)
  let S := aux + 1024             -- scratch / pre-vote tower block
  let F := aux + 2048             -- fork table
  let exp := aux + 4096           -- expected block

  -- A1: lockout (100,1) still locked at 102 (100 + 2^1 >= 102): no pop
  let w := TWE.put_initA1 T w
  let rc := SolTower.record T 102 w
  let w := TWE.put_expA1 exp rc
  let eq := vCmp T exp 528 w
  let w := report "tower-expiry-locked"
    (if rc == TWE.code_A1 && eq == 1 then 1 else 0) eq

  -- A2: at 103 the same lockout has expired (102 < 103): popped
  let w := TWE.put_initA2 T w
  let rc := SolTower.record T 103 w
  let w := TWE.put_expA2 exp rc
  let eq := vCmp T exp 528 w
  let w := report "tower-expiry-popped"
    (if rc == TWE.code_A2 && eq == 1 then 1 else 0) eq

  -- B: doubling chain, votes 100..107 from an empty tower
  let w := TWE.put_initB T w
  let rc := recordRange T 100 107 w
  let w := TWE.put_expB exp rc
  let eq := vCmp T exp 528 w
  let w := report "tower-doubling"
    (if rc == TWE.code_B && eq == 1 then 1 else 0) eq

  -- C: 32 votes (200..231) fill the tower; the 32nd pops the front
  -- lockout into the root (code 2)
  let w := TWE.put_initC T w
  let rc := recordRange T 200 231 w
  let w := TWE.put_expC exp rc
  let eq := vCmp T exp 528 w
  let w := report "tower-root-advance"
    (if rc == TWE.code_C && eq == 1 then 1 else 0) eq

  -- D: a slot <= last voted is ignored, state untouched
  let w := TWE.put_initD T w
  let rc := SolTower.record T 105 w
  let w := TWE.put_expD exp rc
  let eq := vCmp T exp 528 w
  let w := report "tower-ignore-old"
    (if rc == TWE.code_D && eq == 1 then 1 else 0) eq

  -- E: lockout (fork-choice) check on a forked slot graph
  let w := TWE.put_initE T w
  let w := TWE.put_forks F w
  let e1 := SolTower.canVote T S F 103 w
  let e2 := SolTower.canVote T S F 106 e1
  let e3 := SolTower.canVote T S F 102 e2
  let w := report "tower-canvote"
    (if e1 == TWE.code_E1 && e2 == TWE.code_E2 && e3 == TWE.code_E3
     then 1 else 0) e3

  -- F: threshold checks (depth 8, size 2/3) incl. the skip rule
  let w := TWE.put_initF T w              -- post-vote tower
  let w := TWE.put_initF S w              -- pre-vote tower, identical
  let f1 := SolTower.thresholdOk S T 8 0 100 2 3 w    -- skip rule -> pass
  let w := TWE.put_initFpreDiff S f1      -- pre without the (300, 9) record
  let f2 := SolTower.thresholdOk S T 8 60 100 2 3 w   -- 60% < 2/3 -> fail
  let f3 := SolTower.thresholdOk S T 8 70 100 2 3 f2  -- 70% > 2/3 -> pass
  let w := TWE.put_initFshallow T f3      -- 5-deep tower: no depth-8 lockout
  let f4 := SolTower.thresholdOk S T 8 0 100 2 3 w    -- -> pass
  let w := report "tower-threshold"
    (if f1 == 1 && f2 == 0 && f3 == 1 && f4 == 1 then 1 else 0) f4

  -- G: switch decisions (E's tower and fork table)
  let w := TWE.put_initE T w
  let g1 := SolTower.switchOk T F 103 99 100 w   -- descendant: no switch
  let g2 := SolTower.switchOk T F 106 30 100 g1  -- 30% < 38%: switch ok
  let g3 := SolTower.switchOk T F 106 45 100 g2  -- 45% > 38%: refused
  let w := report "tower-switch"
    (if g1 == TWE.code_G1 && g2 == TWE.code_G2 && g3 == TWE.code_G3
     then 1 else 0) g3

  -- H: fraction comparisons (hand-verified arithmetic). fracGt/fracLt
  -- are pure (no world token), so the report must thread the live
  -- token `w` -- threading a pure result instead would orphan the
  -- whole preceding effect chain.
  let h1 := SolTower.fracGt 70 100 2 3
  let h2 := SolTower.fracGt 60 100 2 3
  let h3 := SolTower.fracLt 30 100 19 50
  let h4 := SolTower.fracLt 45 100 19 50
  let w := report "tower-frac"
    (if h1 == 1 && h2 == 0 && h3 == 1 && h4 == 0 then 1 else 0) w
  after w 0
