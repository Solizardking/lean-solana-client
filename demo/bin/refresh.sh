#!/usr/bin/env bash
# Rebuild the lsc live programs and refresh the prebuilt copies + checksums used by demo/Dockerfile.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH=$HOME/.elan/bin:$PATH
L=./.lake/build/bin/lsc; C=prog/crypto
[ -x $L ] || lake build
$L build out/live_ring prog/pp_lib.lean demo/prog/live_io.lean demo/prog/live_ring.lean >/dev/null
$L build out/live_crypto prog/pp_lib.lean $C/util.lean $C/sha2_compress.lean $C/sha2.lean $C/sha256x8_gen.lean \
  $C/sha256x8.lean $C/ed25519_gen.lean $C/ed25519.lean demo/prog/live_io.lean demo/prog/live_crypto.lean >/dev/null 2>&1
cp out/live_ring out/live_crypto demo/bin/
cd demo/bin && sha256sum live_ring live_crypto > SHA256SUMS && cat SHA256SUMS
