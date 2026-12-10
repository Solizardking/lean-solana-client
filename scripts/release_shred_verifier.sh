#!/usr/bin/env bash
# Build the pinned Linux x86-64 release of lean-shred-verify.
#
#   bash scripts/release_shred_verifier.sh [VERSION]      (default 0.1.0)
#
# Requires Linux x86-64, the toolchain in lean-toolchain, Python 3.8+, GNU tar
# and a clean worktree (set ALLOW_DIRTY=1 for a local trial; BUILDINFO then
# says dirty). Builds the Lean backend twice and refuses to package unless the
# two builds are byte-identical, runs the receipt and batch tests, assembles
#   out/release/lean-shred-verify-VERSION-linux-x86_64/
#     bin/lean-shred-verify      launcher (python3)
#     lib/                       lean_shred_verify.py, shred_receipt.py
#     libexec/shred_receipt_backend   static ELF built by lsc from prog/
#     share/fixtures/            64 Agave v4.4.2 shreds, used by --self-test
#     BUILDINFO.json README.md LICENSE
# then writes a deterministic .tar.gz (sorted, mtime = commit time, uid 0) and
# SHA256SUMS next to it, and runs --self-test from an unpacked copy outside the
# checkout. Nothing is uploaded or signed.
set -euo pipefail
cd "$(dirname "$0")/.."
VERSION="${1:-0.1.0}"
[[ "$VERSION" =~ ^[0-9]+\.[0-9]+\.[0-9]+([.-][0-9A-Za-z.]+)?$ ]] || { echo "bad version: $VERSION" >&2; exit 2; }
export PATH="$HOME/.elan/bin:$PATH"
die() { echo "release: $*" >&2; exit 1; }

[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]] || die "Linux x86-64 only"
want_lean="$(sed -n 's/^leanprover\/lean4:v//p' lean-toolchain)"
have_lean="$(lean --version | sed -n 's/^Lean (version \([0-9.]*\),.*/\1/p')"
[[ -n "$want_lean" && "$have_lean" == "$want_lean" ]] || die "lean $have_lean on PATH, lean-toolchain pins $want_lean"
python3 -c 'import sys; sys.exit(sys.version_info < (3, 8))' || die "python3 >= 3.8 required"
tar --version | head -1 | grep -q 'GNU tar' || die "GNU tar required (deterministic archive flags)"

commit="$(git rev-parse HEAD)"
dirty=false
if [[ -n "$(git status --porcelain --untracked-files=no)" ]]; then
  [[ "${ALLOW_DIRTY:-0}" == 1 ]] || die "worktree has uncommitted changes (ALLOW_DIRTY=1 to package anyway)"
  dirty=true
fi
export SOURCE_DATE_EPOCH="$(git log -1 --format=%ct)"

echo "== build backend (twice, must match)"
bash scripts/build_shred_receipt.sh
first="$(sha256sum out/shred_receipt_backend | cut -d' ' -f1)"
bash scripts/build_shred_receipt.sh
second="$(sha256sum out/shred_receipt_backend | cut -d' ' -f1)"
[[ "$first" == "$second" ]] || die "backend build is not reproducible: $first vs $second"

echo "== tests"
python3 tests/shred/receipt_test.py
python3 tests/shred/batch_test.py

name="lean-shred-verify-$VERSION-linux-x86_64"
rel="out/release"
stage="$rel/$name"
rm -rf -- "$stage" "$rel/$name.tar.gz"
mkdir -p "$stage"/{bin,lib,libexec,share/fixtures}
install -m 0755 out/shred_receipt_backend "$stage/libexec/shred_receipt_backend"
install -m 0644 scripts/lean_shred_verify.py scripts/shred_receipt.py "$stage/lib/"
(cd tests/shred/fixtures && sha256sum -c --quiet SHA256SUMS) || die "fixture checksums do not match"
install -m 0644 tests/shred/fixtures/* "$stage/share/fixtures/"
install -m 0644 LICENSE "$stage/LICENSE"
install -m 0644 docs/SHRED-VERIFIER.md "$stage/README.md"
cat > "$stage/bin/lean-shred-verify" <<'EOF'
#!/bin/sh
# lean-shred-verify launcher: resolves its own directory, then runs the CLI.
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P) || exit 2
exec python3 -I "$here/../lib/lean_shred_verify.py" "$@"
EOF
chmod 0755 "$stage/bin/lean-shred-verify"

python3 - "$stage" "$VERSION" "$commit" "$dirty" "$have_lean" "$first" "$SOURCE_DATE_EPOCH" <<'EOF'
import json, sys
stage, version, commit, dirty, lean, backend, epoch = sys.argv[1:]
info = {
    "name": "lean-shred-verify", "version": version, "target": "linux-x86_64",
    "git_commit": commit, "git_dirty": dirty == "true", "source_date_epoch": int(epoch),
    "lean": lean, "backend_sha256": backend, "backend_reproducible": True,
    "shred_layout": "agave-v4.4.2-merkle", "receipt_schema": "lsc.shred-batch-receipt.v1",
    "runtime": "python3 >= 3.8 (standard library only); no network, no keys, no wallet",
}
with open(f"{stage}/BUILDINFO.json", "w") as f:
    json.dump(info, f, indent=2, sort_keys=True)
    f.write("\n")
EOF

echo "== archive"
find "$stage" -type d -exec chmod 0755 {} +   # independent of umask
find "$stage" -exec touch -h -d "@$SOURCE_DATE_EPOCH" {} +
tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
    --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
    -C "$rel" -cf - "$name" | gzip -n -9 > "$rel/$name.tar.gz"
(cd "$rel" && sha256sum "$name.tar.gz" > SHA256SUMS && sha256sum "$name/libexec/shred_receipt_backend" >> SHA256SUMS)

echo "== self-test from an unpacked copy outside the checkout"
check="$(mktemp -d)"
trap 'rm -rf -- "$check"' EXIT
tar -C "$check" -xzf "$rel/$name.tar.gz"
(cd / && "$check/$name/bin/lean-shred-verify" --self-test)
cat "$rel/SHA256SUMS"
echo "release: $rel/$name.tar.gz"
