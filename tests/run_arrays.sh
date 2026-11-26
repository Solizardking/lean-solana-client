#!/usr/bin/env bash
# Array / ByteArray: push/get/set/pop/size + persistence (rerooting) across build modes
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
for mode in "" "--no-ra" "--no-inline"; do
  $L build $mode out/arr tests/arrays/arr.lean >/dev/null 2>&1 || { echo "FAIL build $mode"; fail=1; continue; }
  out=$(./out/arr); rc=$?
  if [ $rc = 42 ] && [ "$out" = "arrays ok" ]; then echo "PASS arrays ${mode:-default}"; else echo "FAIL arrays ${mode:-default} rc=$rc"; fail=1; fi
done
exit $fail
