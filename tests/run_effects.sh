#!/usr/bin/env bash
# Effect-safety regression tests.
cd "$(dirname "$0")/.."
LSC=./.lake/build/bin/lsc; mkdir -p out/tests; fail=0
$LSC build out/tests/ok_two_writes tests/effects/ok_two_writes.lean >/dev/null || { echo "FAIL build ok_two_writes"; fail=1; }
got=$(./out/tests/ok_two_writes); want=$'tick\ntick\nA\nB'
if [ "$got" == "$want" ]; then echo "PASS ok_two_writes (stdout = tick,tick,A,B)"; else echo "FAIL ok_two_writes: got [$got]"; fail=1; fi
n=$(strace -e trace=write ./out/tests/ok_two_writes 2>&1 >/dev/null | grep -c '^write(1, "tick\\n", 5)')
[ "$n" == 2 ] && echo "PASS ok_two_writes strace: 2 identical write(1,\"tick\\n\",5) syscalls" || { echo "FAIL strace count $n"; fail=1; }
for t in bad_unused bad_fork bad_stale_branch bad_pure_cut; do
  if out=$($LSC build out/tests/$t tests/effects/$t.lean 2>&1); then echo "FAIL $t was accepted"; fail=1
  else echo "PASS $t rejected: $(echo "$out" | head -1)"; fi
done
# Demonstrate the hazard the checker prevents (unchecked build of bad_unused):
$LSC build-unchecked out/tests/bad_unused_unchecked tests/effects/bad_unused.lean >/dev/null
echo "INFO unchecked bad_unused prints: [$(./out/tests/bad_unused_unchecked | tr '\n' ' ')] (Lean DCE dropped the discarded write)"
exit $fail
