#!/usr/bin/env bash
# Assemble the Docker build context for the Lean MCP service (mcp/Dockerfile) and print the deploy command.
#   mcp/build-context.sh [SOS_DIR]     SOS_DIR = a checkout of Solizardking/solanaOS-lean (default: clone, private)
# The context holds: sos/ (theorems, Sbpf oracle), lsc/ (this repo), server/, pocweb/ (static PoC pages).
# poc/ and Poc/ differ only by case, so the static pages are moved to pocweb/ (macOS-safe).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; REPO="$(cd "$HERE/.." && pwd)"
OUT="${CTX_DIR:-$HERE/.build-ctx}"; SOS_REF="${SOS_REF:-6e18963}"
SOS="${1:-}"
if [ -z "$SOS" ]; then
  SOS="$HERE/.sos-checkout"; [ -d "$SOS/.git" ] || gh repo clone Solizardking/solanaOS-lean "$SOS" -- -q
  git -C "$SOS" checkout -q "$SOS_REF"
fi
rm -rf "$OUT"; mkdir -p "$OUT/sos" "$OUT/lsc"
(cd "$SOS"  && tar c --exclude=.git --exclude=.lake --exclude=target --exclude=oracle/.work .) | tar x -C "$OUT/sos"
(cd "$REPO" && tar c --exclude=.git --exclude=.lake --exclude=out --exclude=visuals --exclude='*.mp4' --exclude=evidence \
   --exclude=mcp --exclude=./poc --exclude=.DS_Store .) | tar x -C "$OUT/lsc"
mv "$OUT/sos/poc/web" "$OUT/pocweb"; rm -rf "$OUT/sos/poc" "$OUT/lsc/poc"
cp -r "$HERE/server" "$OUT/server"; cp "$HERE/Dockerfile" "$HERE/fly.toml" "$OUT/"
printf '{"sos_commit":"%s","lsc_commit":"%s","lean_toolchain":"%s"}\n' "$(git -C "$SOS" rev-parse --short HEAD)" \
  "$(git -C "$REPO" rev-parse --short HEAD)" "$(cat "$SOS/lean-toolchain")" > "$OUT/build-info.json"
echo "context: $OUT"
echo "deploy : (cd $OUT && fly deploy . -c fly.toml -a musebook-lean-poc --ha=false --remote-only)"
