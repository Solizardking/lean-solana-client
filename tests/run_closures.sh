#!/usr/bin/env bash
# closures: pap / app (exact, under-, over-application), lambdas, boxed builtin wrappers
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
for mode in "" "--no-ra" "--no-inline"; do
  $L build $mode out/clo tests/closures/clo.lean >/dev/null 2>&1 || { echo "FAIL build $mode"; fail=1; continue; }
  out=$(./out/clo); rc=$?
  if [ $rc = 42 ] && [ "$out" = "closures ok" ]; then echo "PASS closures ${mode:-default}"; else echo "FAIL closures ${mode:-default} rc=$rc"; fail=1; fi
done
exit $fail
