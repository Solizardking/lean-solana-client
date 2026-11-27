#!/usr/bin/env bash
# SIMD smoke: CPUID feature detection + EVEX/IFMA encoding exercise.
# On a host with AVX-512 + IFMA + VAES + SHA-NI (the dev VM, the Railway demo host) the
# flags must read sha=1 ifma=1 vaes=1 and the arithmetic checks must be exact.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
$L build out/simdsmoke prog/pp_lib.lean prog/crypto/util.lean tests/crypto/simd_smoke.lean >/dev/null 2>&1 || { echo "FAIL build simd_smoke"; exit 1; }
out=$(./out/simdsmoke); echo "$out"
echo "$out" | grep -q "zadd=14" || { echo "FAIL zmm add"; fail=1; }
if grep -qm1 avx512ifma /proc/cpuinfo; then
  echo "$out" | grep -q "ifma=1" || { echo "FAIL ifma detect"; fail=1; }
  echo "$out" | grep -q "madd52=4503599627370495" || { echo "FAIL madd52"; fail=1; }
fi
if grep -qm1 sha_ni /proc/cpuinfo; then
  echo "$out" | grep -q "sha=1" || { echo "FAIL sha detect"; fail=1; }
fi
if grep -qm1 vaes /proc/cpuinfo; then
  echo "$out" | grep -q "vaes=1" || { echo "FAIL vaes detect"; fail=1; }
fi
[ $fail = 0 ] && echo "PASS simd smoke"
exit $fail
