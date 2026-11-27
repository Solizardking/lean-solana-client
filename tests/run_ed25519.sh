#!/usr/bin/env bash
# Ed25519: RFC 8032 §7.1 vectors (pubkey, sign, verify, tampered R/S/msg rejected),
# 200 seeded random cross-checks against libsodium (reference oracle, not linked),
# and malleability: S + L must be rejected.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
python3 scripts/gen_sha2.py >/dev/null; python3 scripts/gen_ed25519.py >/dev/null
SRC="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean tests/crypto/ed_vectors.lean"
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
# AVX-512-IFMA field multiplication must agree limb-for-limb with the scalar path
$L build out/edfmul prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean tests/crypto/ed_fmul.lean >/dev/null 2>&1 || { echo "FAIL build edfmul"; fail=1; }
if ./out/edfmul | grep -q "fmulV mismatches=0"; then echo "PASS fmulV (AVX-512-IFMA) == fmulSc (4000 mul + 2000 sq, limb-exact)"; else echo "FAIL fmulV consistency"; fail=1; fi
# strict verify (small-order A/R rejected; the cofactorless identity forgery is accepted by plain verify)
$L build out/edstrict prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean tests/crypto/ed_strict.lean >/dev/null 2>&1
python3 scripts/ed_strict_bin.py /tmp/lsc_es_exp.txt > /tmp/lsc_es.bin
if diff <(./out/edstrict < /tmp/lsc_es.bin) /tmp/lsc_es_exp.txt >/dev/null; then echo "PASS ed25519 verifyStrict: small-order A/R rejected, 20 honest sigs accepted (26/26)"; else echo "FAIL verifyStrict"; fail=1; fi
exit $fail
