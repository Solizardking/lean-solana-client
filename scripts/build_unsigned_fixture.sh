#!/usr/bin/env bash
set -euo pipefail
[[ "$#" == 1 && "$1" == /* ]] || exit 1
out="$1"
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]] || exit 1
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
lake build lsc
.lake/build/bin/lsc build "$tmp/fixture" prog/pp_lib.lean prog/crypto/util.lean prog/solana/unsigned_message.lean prog/solana/main_unsigned_fixture.lean
timeout 30 "$tmp/fixture" > "$tmp/messages.bin"
python3 -I - "$tmp/messages.bin" <<'PY'
import pathlib, struct, sys
raw = pathlib.Path(sys.argv[1]).read_bytes()
prefix = bytes([1,0,1,3]) + bytes([17])*32 + bytes([34])*32 + bytes(32) + bytes([51])*32
prefix += bytes([1,2,2,0,1,12]) + struct.pack("<I", 2)
expected = b"".join(prefix + struct.pack("<Q", n) for n in (0,1,1234567,2**64-1))
if raw != expected:
    raise SystemExit("native bytes differ from independent fixture oracle")
print("4 synthetic unsigned messages: 600 bytes matched")
PY
cp -- "$tmp/messages.bin" "$out"
