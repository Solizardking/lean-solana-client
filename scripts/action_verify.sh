#!/usr/bin/env bash
set -euo pipefail
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]] || { echo 'Linux x86-64 required' >&2; exit 1; }
case "$CLAWD_NATIVE_FIXTURES" in true|false) ;; *) exit 1;; esac
client="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
workspace="$(realpath -e -- "$GITHUB_WORKSPACE")"
toolchain="$(cat "$client/lean-toolchain")"
[[ "$toolchain" == leanprover/lean4:v4.36.0 ]] || exit 1
proofs=()
while IFS= read -r rel || [[ -n "$rel" ]]; do
  [[ -n "$rel" ]] || continue
  [[ "$rel" != /* && "$rel" == *.lean ]] || exit 1
  file="$(realpath -e -- "$workspace/$rel")"
  [[ "$file" == "$workspace/"* && -f "$file" && "$file" == *.lean ]] || exit 1
  proofs+=("$file")
done <<< "$CLAWD_PROOF_FILES"
[[ "${#proofs[@]}" -gt 0 ]] || exit 1
work="$(mktemp -d "$RUNNER_TEMP/clawd-verify.XXXXXX")"
export ELAN_HOME="$work/elan"
mkdir -p "$work/bootstrap"
curl -fsSL --retry 3 -o "$work/bootstrap/elan.tar.gz" https://github.com/leanprover/elan/releases/download/v4.2.2/elan-x86_64-unknown-linux-gnu.tar.gz
tar -xzf "$work/bootstrap/elan.tar.gz" -C "$work/bootstrap"
"$work/bootstrap/elan-init" -y --no-modify-path --default-toolchain none
export PATH="$ELAN_HOME/bin:$PATH"
elan toolchain install "$toolchain"
cd "$client"
lake env lean --version
for file in "${proofs[@]}"; do
  sha256sum -- "$file"
  lake env lean -DwarningAsError=true "$file"
done
fixture=""
if [[ "$CLAWD_NATIVE_FIXTURES" == true ]]; then
  fixture="$work/unsigned-messages.bin"
  bash scripts/build_unsigned_fixture.sh "$fixture"
fi
printf 'proof-count=%s\ntoolchain=%s\nnative-fixture-path=%s\n' "${#proofs[@]}" "$toolchain" "$fixture" >> "$GITHUB_OUTPUT"
