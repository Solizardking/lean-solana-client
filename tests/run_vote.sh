#!/usr/bin/env bash
# Vote encoder: byte-exact vectors against hand-computed Agave vote-program
# bincode (scripts/gen_vote_expected.py constructs the expected bytes field
# by field, independently of the Lean encoder). See PHASE5-VOTING.md.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
export PATH="$HOME/.elan/bin:$PATH"   # lsc shells out to `lean`
mkdir -p out tests/solana
B="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean prog/crypto/x25519.lean prog/crypto/aesgcm.lean prog/crypto/hkdf.lean prog/net/sys.lean prog/quic/proto.lean prog/quic/cert_gen.lean prog/quic/client.lean"

python3 scripts/gen_vote_expected.py > tests/solana/expected.lean || { echo "FAIL gen expected"; exit 1; }

$L build out/vote_vectors $B prog/solana/vote.lean tests/solana/expected.lean tests/solana/vectors.lean >/dev/null 2>&1 \
  || { echo "FAIL build vectors"; fail=1; }
if [ -x out/vote_vectors ]; then
  out=$(./out/vote_vectors)
  echo "$out"
  n=$(echo "$out" | grep -c "^PASS ")
  [ "$n" = 3 ] && echo "PASS vote vectors (3/3)" || { echo "FAIL vote vectors ($n/3)"; fail=1; }
fi
exit $fail
