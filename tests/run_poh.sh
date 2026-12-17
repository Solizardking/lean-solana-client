#!/usr/bin/env bash
# Slot replay front end (P4, slice 1): one slot made by Agave v4.4.2 (real
# entries, real transactions, Agave's own Shredder; committed under
# tests/poh/fixtures/, regenerated only by scripts/shred_fixtures, bin
# poh_fixtures) run through the Lean client: shred verify, chained Merkle
# roots, deshred, Vec<Entry> parse, ed25519 sigverify, Proof of History,
# tamper cases, and Reed-Solomon recovery of dropped data shreds (11 tests).
# scripts/poh_bin.py only transcribes the files, so this needs no cargo.
# See PHASE4-POH.md.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
export PATH="$HOME/.elan/bin:$PATH"   # lsc shells out to `lean`
mkdir -p out
CRYPTO="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean"

(cd tests/poh/fixtures && sha256sum -c --quiet SHA256SUMS) || { echo "FAIL fixture checksums"; exit 1; }
rm -f out/poh
$L build out/poh $CRYPTO prog/shred/shred.lean prog/shred/fec.lean prog/entry/entry.lean tests/report.lean tests/poh/poh.lean >out/poh_build.log 2>&1 \
  || { echo "FAIL build poh"; tail -40 out/poh_build.log; fail=1; }
if [ -x out/poh ]; then
  out=$(python3 -I scripts/poh_bin.py tests/poh/fixtures | ./out/poh)
  echo "$out"
  n=$(echo "$out" | grep -c "^PASS ")
  [ "$n" = 11 ] && echo "PASS poh slot replay (11/11)" || { echo "FAIL poh slot replay ($n/11)"; fail=1; }
fi
exit $fail
