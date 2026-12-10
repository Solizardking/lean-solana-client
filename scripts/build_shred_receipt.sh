#!/usr/bin/env bash
# Build the offline receipt bridge on the lsc Linux x86-64 target.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH" # lsc shells out to lean
if [[ "$(uname -s):$(uname -m)" != Linux:x86_64 ]]; then
  echo "The shred receipt backend requires Linux x86-64." >&2
  exit 1
fi
lake build lsc
mkdir -p out
# Don't publish an incomplete binary if compilation fails.
tmp=$(mktemp -d out/receipt-build.XXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
.lake/build/bin/lsc build "$tmp/shred_receipt_backend" \
  prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean \
  prog/crypto/sha256ni.lean prog/crypto/sha2.lean \
  prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean \
  prog/shred/shred.lean prog/shred/receipt.lean
mv -f "$tmp/shred_receipt_backend" out/shred_receipt_backend
