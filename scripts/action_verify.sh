#!/usr/bin/env bash
set -euo pipefail
fail() { echo "CLAWD Lean Solana Verify: $*" >&2; exit 1; }
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]] || fail 'Linux x86-64 runners are required'
case "$CLAWD_NATIVE_FIXTURES" in true|false) ;; *) fail "native-fixtures must be 'true' or 'false'";; esac
client="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
workspace="$(realpath -e -- "$GITHUB_WORKSPACE")"
toolchain="$(cat "$client/lean-toolchain")"
[[ "$toolchain" == leanprover/lean4:v4.36.0 ]] || fail "unexpected pinned toolchain '$toolchain'"
proofs=()
while IFS= read -r rel || [[ -n "$rel" ]]; do
  rel="${rel%$'\r'}"
  [[ -n "$rel" ]] || continue
  [[ "$rel" != /* && "$rel" == *.lean ]] || fail "proof path must be a workspace-relative .lean file: '$rel'"
  file="$(realpath -e -- "$workspace/$rel")" || fail "proof file not found: '$rel'"
  [[ "$file" == "$workspace/"* && -f "$file" && "$file" == *.lean ]] || fail "proof path escapes the workspace or is not a regular .lean file: '$rel'"
  proofs+=("$file")
done <<< "$CLAWD_PROOF_FILES"
[[ "${#proofs[@]}" -gt 0 ]] || fail 'proof-files is empty'
work="$(mktemp -d "$RUNNER_TEMP/clawd-verify.XXXXXX")"
export ELAN_HOME="$work/elan"
mkdir -p "$work/bootstrap"
curl -fsSL --retry 3 -o "$work/bootstrap/elan.tar.gz" https://github.com/leanprover/elan/releases/download/v4.2.2/elan-x86_64-unknown-linux-gnu.tar.gz
# Pinned SHA-256 of the elan v4.2.2 Linux x86-64 release asset (matches GitHub's published asset digest).
echo "40ec208731c4696ac80982ca29e7ad4c2c7c4fe410964d0131c581dd3240de79  $work/bootstrap/elan.tar.gz" | sha256sum -c --quiet - || fail 'elan download checksum mismatch'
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
