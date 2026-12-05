#!/usr/bin/env bash
# Vote account creation tx: byte-exact message against the independent
# Python construction in scripts/gen_init_expected.py, both signatures
# verified in-repo. See PHASE5-SLICE2.md.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
export PATH="$HOME/.elan/bin:$PATH"   # lsc shells out to `lean`
mkdir -p out tests/solana
B="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean prog/crypto/x25519.lean prog/crypto/aesgcm.lean prog/crypto/hkdf.lean prog/net/sys.lean prog/quic/proto.lean prog/quic/cert_gen.lean prog/quic/client.lean"

python3 scripts/gen_init_expected.py > tests/solana/init_expected.lean || { echo "FAIL gen expected"; exit 1; }

$L build out/init_vectors $B prog/solana/init.lean tests/solana/init_expected.lean tests/report.lean tests/solana/init_vectors.lean >/dev/null 2>&1 \
  || { echo "FAIL build vectors"; fail=1; }
if [ -x out/init_vectors ]; then
  out=$(./out/init_vectors)
  echo "$out"
  n=$(echo "$out" | grep -c "^PASS ")
  [ "$n" = 1 ] && echo "PASS init vectors (1/1)" || { echo "FAIL init vectors ($n/1)"; fail=1; }
fi
exit $fail
