#!/usr/bin/env bash
# One-command live demo: builds lsc (if needed), compiles the live benchmark programs with lsc,
# compiles the C reference ring with gcc, then serves the dashboard.
#   ./demo/run.sh                 # http://127.0.0.1:8787/
#   PORT=9000 ./demo/run.sh --serial --slice 2.5
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
mkdir -p out
[ -x ./.lake/build/bin/lsc ] || lake build
L=./.lake/build/bin/lsc
CR="prog/crypto"
python3 scripts/gen_sha2.py >/dev/null 2>&1 || true
python3 scripts/gen_sha256x8.py >/dev/null 2>&1 || true
python3 scripts/gen_ed25519.py >/dev/null 2>&1 || true
echo "[lsc] out/live_ring"
$L build out/live_ring prog/pp_lib.lean demo/prog/live_io.lean demo/prog/live_ring.lean >/dev/null
echo "[lsc] out/live_crypto"
$L build out/live_crypto prog/pp_lib.lean $CR/util.lean $CR/sha2_compress.lean $CR/sha256ni.lean $CR/sha2.lean \
  $CR/sha256x8_gen.lean $CR/sha256x8.lean $CR/ed25519_gen.lean $CR/ed25519.lean \
  demo/prog/live_io.lean demo/prog/live_crypto.lean 2>&1 | grep -E "^lsc:|error" || true
[ -x out/live_crypto ] || { echo "live_crypto build failed"; exit 1; }
echo "[gcc, reference only] out/ring_live_c"
gcc -O2 -o out/ring_live_c demo/c/ring_live.c
python3 -c "import nacl" 2>/dev/null || echo "note: PyNaCl missing -> libsodium rows hidden (pip install pynacl)"
python3 -c "import cryptography" 2>/dev/null || echo "note: cryptography missing -> openssl ed25519 rows hidden"
exec python3 demo/server.py --port "${PORT:-8787}" "$@"
