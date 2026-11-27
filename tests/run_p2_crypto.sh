#!/usr/bin/env bash
# P2 crypto: AES-128 / AES-128-GCM (McGrew-Viega test cases, FIPS-197 C.1, 75 random vs pyca),
# HMAC-SHA256 (RFC 4231), HKDF (RFC 5869), X25519 (RFC 7748 §5.2 incl. 1000 iterations, §6.1),
# plus random cross-checks. Oracles are Python libs used as references only (not linked).
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
python3 scripts/gen_sha2.py >/dev/null; python3 scripts/gen_ed25519.py >/dev/null
G="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/aesgcm.lean tests/crypto/gcm_vectors.lean"
K="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean prog/crypto/x25519.lean prog/crypto/hkdf.lean tests/crypto/kdf_vectors.lean"
for mode in "" "--no-ra" "--no-inline"; do
  m=${mode:-default}
  $L build $mode out/gcmv $G >/dev/null 2>&1 || { echo "FAIL build gcm $m"; fail=1; continue; }
  for k in nist random; do
    python3 scripts/gcm_vectors_bin.py $k /tmp/lsc_gexp.txt > /tmp/lsc_g.bin
    n=$(grep -c seal= /tmp/lsc_gexp.txt)
    if diff <(./out/gcmv < /tmp/lsc_g.bin) /tmp/lsc_gexp.txt >/dev/null; then echo "PASS aes128-gcm $k $m ($n/$n seal+open+tamper)"; else echo "FAIL aes128-gcm $k $m"; fail=1; fi
  done
  $L build $mode out/kdfv $K >/dev/null 2>&1 || { echo "FAIL build kdf $m"; fail=1; continue; }
  python3 scripts/kdf_vectors_bin.py /tmp/lsc_kexp.txt > /tmp/lsc_k.bin
  n=$(wc -l < /tmp/lsc_kexp.txt)
  if diff <(./out/kdfv < /tmp/lsc_k.bin) /tmp/lsc_kexp.txt >/dev/null; then echo "PASS hmac/hkdf/x25519 $m ($n/$n lines)"; else echo "FAIL hmac/hkdf/x25519 $m"; fail=1; fi
done
exit $fail
