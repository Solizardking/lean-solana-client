#!/usr/bin/env bash
# Tower + fork choice: expected blocks and decision codes come from an
# independent Python implementation of the PHASE5-VOTING.md rules
# (scripts/gen_tower_expected.py). See PHASE5-SLICE2.md.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
export PATH="$HOME/.elan/bin:$PATH"   # lsc shells out to `lean`
mkdir -p out tests/solana
B="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean prog/crypto/x25519.lean prog/crypto/aesgcm.lean prog/crypto/hkdf.lean prog/net/sys.lean prog/quic/proto.lean prog/quic/cert_gen.lean prog/quic/client.lean"

python3 scripts/gen_tower_expected.py > tests/solana/tower_expected.lean || { echo "FAIL gen expected"; exit 1; }

$L build out/tower_vectors $B prog/solana/tower.lean tests/solana/tower_expected.lean tests/report.lean tests/solana/tower_vectors.lean >/dev/null 2>&1 \
  || { echo "FAIL build vectors"; fail=1; }
if [ -x out/tower_vectors ]; then
  out=$(./out/tower_vectors)
  echo "$out"
  n=$(echo "$out" | grep -c "^PASS ")
  [ "$n" = 9 ] && echo "PASS tower vectors (9/9)" || { echo "FAIL tower vectors ($n/9)"; fail=1; }
fi
exit $fail
