#!/usr/bin/env bash
# Build the lsc-vote driver binary (out/lsc-vote) used by
# scripts/vote_loop.py. See PHASE5-SLICE2.md.
set -eu; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc
export PATH="$HOME/.elan/bin:$PATH"   # lsc shells out to `lean`
mkdir -p out
B="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean prog/crypto/x25519.lean prog/crypto/aesgcm.lean prog/crypto/hkdf.lean prog/net/sys.lean prog/quic/proto.lean prog/quic/cert_gen.lean prog/quic/client.lean"
$L build out/lsc-vote $B prog/solana/vote.lean prog/solana/tower.lean prog/solana/init.lean prog/solana/switch.lean prog/solana/main_vote.lean
echo "built out/lsc-vote"
