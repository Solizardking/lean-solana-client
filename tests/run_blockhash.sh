#!/usr/bin/env bash
# Blockhash injection (prog/solana/blockhash.lean): the Listen
# blockhash-cache port. Vectors build real SolTx.transfer / SolVote.voteTx
# transactions, inject a new blockhash, and check the message is
# byte-identical to building with that blockhash from the start, that the
# offset lands at +165, and that the zero-hash guard behaves. Spec and
# kernel-checked theorems: Poc/Blockhash.lean.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
export PATH="$HOME/.elan/bin:$PATH"   # lsc shells out to `lean`
mkdir -p out tests/solana
B="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean prog/crypto/x25519.lean prog/crypto/aesgcm.lean prog/crypto/hkdf.lean prog/net/sys.lean prog/quic/proto.lean prog/quic/cert_gen.lean prog/quic/client.lean"

python3 scripts/gen_vote_expected.py > tests/solana/expected.lean || { echo "FAIL gen expected"; exit 1; }

$L build out/blockhash_vectors $B prog/solana/tx.lean prog/solana/vote.lean prog/solana/blockhash.lean tests/solana/expected.lean tests/solana/blockhash_vectors.lean >/dev/null 2>&1 \
  || { echo "FAIL build vectors"; fail=1; }
if [ -x out/blockhash_vectors ]; then
  out=$(./out/blockhash_vectors)
  echo "$out"
  n=$(echo "$out" | grep -c "^PASS ")
  [ "$n" = 3 ] && echo "PASS blockhash vectors (3/3)" || { echo "FAIL blockhash vectors ($n/3)"; fail=1; }
fi
exit $fail
