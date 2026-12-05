#!/usr/bin/env bash
# UpdateVoteStateSwitch tx: byte-exact message against the independent
# Python construction in scripts/gen_switch_expected.py, signature
# verified in-repo. See PHASE5-SLICE2.md.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
export PATH="$HOME/.elan/bin:$PATH"   # lsc shells out to `lean`
mkdir -p out tests/solana
B="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean prog/crypto/x25519.lean prog/crypto/aesgcm.lean prog/crypto/hkdf.lean prog/net/sys.lean prog/quic/proto.lean prog/quic/cert_gen.lean prog/quic/client.lean"

python3 scripts/gen_switch_expected.py > tests/solana/switch_expected.lean || { echo "FAIL gen expected"; exit 1; }

$L build out/switch_vectors $B prog/solana/vote.lean prog/solana/switch.lean tests/solana/switch_expected.lean tests/report.lean tests/solana/switch_vectors.lean >/dev/null 2>&1 \
  || { echo "FAIL build vectors"; fail=1; }
if [ -x out/switch_vectors ]; then
  out=$(./out/switch_vectors)
  echo "$out"
  n=$(echo "$out" | grep -c "^PASS ")
  [ "$n" = 1 ] && echo "PASS switch vectors (1/1)" || { echo "FAIL switch vectors ($n/1)"; fail=1; }
fi
exit $fail
