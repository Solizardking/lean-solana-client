#!/usr/bin/env bash
# Gate for the proof-preserving slim loop: clean build (lsc + Poc theorems), #print axioms on
# every theorem, sorry/admit/axiom counts, all 13 tests/run_*.sh suites, ELF sizes + sha256,
# 5-rep crypto benches. Output: $PROOF_LOOP_OUT/<label>/summary.txt (default /tmp/proof-loop).
# Usage: scripts/proof_loop_check.sh <label>
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=4
unset PYTHONNOUSERSITE || true
L=${1:-run}; D=${PROOF_LOOP_OUT:-/tmp/proof-loop}/$L; rm -rf "$D"; mkdir -p "$D"
rm -rf .lake/build out
t0=$(date +%s.%N)
lake build lsc Poc.Amm Poc.Perps >"$D/build.log" 2>&1; brc=$?
t1=$(date +%s.%N)
echo "build_rc=$brc build_s=$(awk "BEGIN{print $t1-$t0}")" | tee "$D/summary.txt"
[ $brc -ne 0 ] && { tail -30 "$D/build.log"; exit 1; }
# axiom audit on every theorem in the repo
thms=$(rg -o --no-filename -N '^\s*theorem\s+(\S+)' -r '$1' Poc Lsc 2>/dev/null | sort -u)
{ echo "import Poc.Amm"; echo "import Poc.Perps"; echo "open Poc.Amm"; for t in $thms; do echo "#print axioms $t"; done; } > /tmp/lsc_axioms.lean
# resolve namespaces: try both plain and namespaced
lake env lean /tmp/lsc_axioms.lean >"$D/axioms.txt" 2>&1; echo "axioms_rc=$?" >>"$D/summary.txt"
echo "theorems=$(echo $thms | wc -w)" >>"$D/summary.txt"
echo "sorry_admit=$(rg -c '\b(sorry|admit)\b' --glob '*.lean' . | awk -F: '{s+=$2}END{print s+0}')" >>"$D/summary.txt"
echo "axiom_decls=$(rg -c '^\s*axiom\b' --glob '*.lean' . | awk -F: '{s+=$2}END{print s+0}')" >>"$D/summary.txt"
echo "lsc_bytes=$(stat -c %s .lake/build/bin/lsc)" >>"$D/summary.txt"
echo "core_loc=$(cat Lsc/*.lean Main.lean | wc -l)" >>"$D/summary.txt"
echo "core_bytes=$(cat Lsc/*.lean Main.lean | wc -c)" >>"$D/summary.txt"
fail=0
for s in run_effects run_closures run_arrays run_sha run_ed25519 run_p2_crypto run_quic run_gossip run_simd run_vote run_tower run_init run_switch; do
  ts=$(date +%s.%N); timeout 1800 bash tests/$s.sh >"$D/$s.log" 2>&1; rc=$?; te=$(date +%s.%N)
  np=$(grep -c '^PASS' "$D/$s.log"); nf=$(grep -c '^FAIL' "$D/$s.log")
  echo "suite $s rc=$rc pass=$np fail=$nf secs=$(awk "BEGIN{print $te-$ts}")" >>"$D/summary.txt"
  [ $rc -ne 0 ] && fail=1
done
# generated ELF sizes (compiler output quality)
find out -maxdepth 3 -type f -perm -u+x ! -name '*.map' -printf '%s %p\n' | sort -k2 >"$D/elfs.txt"
find out -maxdepth 3 -type f -perm -u+x ! -name '*.map' -exec sha256sum {} + | sort -k2 >"$D/elfs.sha"
echo "elf_total_bytes=$(awk '{s+=$1}END{print s}' "$D/elfs.txt") elf_count=$(wc -l <"$D/elfs.txt")" >>"$D/summary.txt"
echo "suites_failed=$fail" >>"$D/summary.txt"
# benches (same builds as bench.sh), 3 reps
CR=prog/crypto; LSC=./.lake/build/bin/lsc
$LSC build out/bench_sha prog/pp_lib.lean $CR/util.lean $CR/sha2_compress.lean $CR/sha256ni.lean $CR/sha2.lean $CR/bench_sha.lean >/dev/null 2>&1
$LSC build out/bench_ed  prog/pp_lib.lean $CR/util.lean $CR/sha2_compress.lean $CR/sha256ni.lean $CR/sha2.lean $CR/ed25519_gen.lean $CR/ed25519.lean $CR/bench_ed.lean >/dev/null 2>&1
$LSC build out/bench_p2  prog/pp_lib.lean $CR/util.lean $CR/sha2_compress.lean $CR/sha256ni.lean $CR/sha2.lean $CR/ed25519_gen.lean $CR/ed25519.lean $CR/aesgcm.lean $CR/x25519.lean $CR/hkdf.lean $CR/bench_p2.lean >/dev/null 2>&1
python3 scripts/ed_vectors_bin.py 2>/dev/null | head -c 137 >/tmp/lsc_ed1.bin
for i in 1 2 3 4 5; do echo "--- rep $i"; timeout 600 ./out/bench_sha; timeout 600 ./out/bench_ed </tmp/lsc_ed1.bin; timeout 600 ./out/bench_p2; done >"$D/bench.txt" 2>&1
sha256sum out/bench_sha out/bench_ed out/bench_p2 >>"$D/elfs.sha"; stat -c '%s %n' out/bench_sha out/bench_ed out/bench_p2 >>"$D/elfs.txt"
cat "$D/summary.txt"
python3 scripts/proof_loop_metrics.py "$D" | tee -a "$D/summary.txt"
