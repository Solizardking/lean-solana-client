#!/usr/bin/env bash
# Ed25519: RFC 8032 §7.1 vectors (pubkey, sign, verify, tampered R/S/msg rejected),
# 200 seeded random cross-checks against libsodium (reference oracle, not linked),
# and malleability: S + L must be rejected.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
python3 scripts/gen_sha2.py >/dev/null; python3 scripts/gen_ed25519.py >/dev/null
SRC="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean tests/crypto/ed_vectors.lean"
good='pubkey=ok sign=ok verify=ok tamperR=rejected tamperS=rejected tamperMsg=(rejected|n/a)$'
for mode in "" "--no-ra" "--no-inline"; do
  $L build $mode out/edv $SRC >/dev/null 2>&1 || { echo "FAIL build $mode"; fail=1; continue; }
  n=$(python3 scripts/ed_vectors_bin.py | ./out/edv | grep -cE "$good")
  [ "$n" = 5 ] && echo "PASS ed25519 RFC 8032 7.1 ${mode:-default} (5/5)" || { echo "FAIL rfc ${mode:-default} ($n/5)"; fail=1; }
done
$L build out/edv $SRC >/dev/null 2>&1
n=$(python3 scripts/ed_random_bin.py random | ./out/edv | grep -cE "$good")
[ "$n" = 200 ] && echo "PASS ed25519 random vs libsodium (200/200)" || { echo "FAIL random ($n/200)"; fail=1; }
n=$(python3 scripts/ed_random_bin.py malleable | ./out/edv | grep -c "pubkey=ok sign=FAIL verify=FAIL")
[ "$n" = 20 ] && echo "PASS ed25519 rejects S+L malleated signatures (20/20)" || { echo "FAIL malleable ($n/20)"; fail=1; }
exit $fail
