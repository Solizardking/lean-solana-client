#!/usr/bin/env bash
# bench.sh — one-command reproducibility for lean-solana-client (VIRAL-PLAN §2.2).
#
#   git clone https://github.com/Solizardking/lean-solana-client && cd lean-solana-client
#   ./bench.sh
#
# Builds lsc, runs the vector/correctness suites, runs the benchmarks, and prints ONE
# paste-ready markdown table (lsc vs same-machine openssl / libsodium / gcc -O2 C baselines),
# INCLUDING the metrics where lsc trails. The full raw output is saved to
# evidence/bench-<date>.txt (repo convention: ranges/receipts, raw output committed).
#
# Expected duration: roughly 10–25 minutes on a small shared-vCPU VM (the vector suites
# build every test in 3 compiler modes; the benchmarks themselves take ~2 minutes).
# Set BENCH_SUITES=0 to skip the suites, BENCH_REPS=N to change benchmark repetitions.
#
# Nothing here is linked into lsc output: openssl/libsodium/gcc are same-run, same-machine
# baselines and test oracles only, exactly as in demo/ and PHASE1.md/PHASE2.md.
set -u
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
# The repo's oracles (PyNaCl for libsodium cross-checks) live in pip --user site-packages;
# some sandboxes set PYTHONNOUSERSITE=1, which would hide them and fake a libsodium failure.
unset PYTHONNOUSERSITE || true

REPS="${BENCH_REPS:-3}"
DATE="$(date +%F)"
RAW="evidence/bench-${DATE}.txt"
[ -e "$RAW" ] && RAW="evidence/bench-${DATE}-$(date +%H%M%S).txt"
mkdir -p evidence out
TMP="$(mktemp -d /tmp/lsc-bench.XXXXXX)"
trap 'rm -rf "$TMP"' EXIT

main() {
  local t_start=$SECONDS
  echo "# lean-solana-client bench.sh — raw run"
  echo
  echo "## Machine / session"
  echo "- date: $(date -Is)"
  echo "- repo commit: $(git rev-parse --short HEAD 2>/dev/null || echo unknown)$(git diff --quiet 2>/dev/null || echo ' (dirty tree)')"
  echo "- CPU: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ *//') (${NCPU} vCPUs online)"
  # No committed lsc binary prints CPUID features yet, so these are the OS-reported flags
  # from /proc/cpuinfo, labelled as such — not binary-detected.
  echo "- SIMD features (OS-reported via /proc/cpuinfo, not binary-detected): ${SIMD:-none found}"
  echo "- OS/kernel: $(uname -srm)"
  echo "- openssl: $(openssl version 2>/dev/null || echo 'not available')"
  echo "- gcc: $(gcc --version 2>/dev/null | head -1 || echo 'not available')"
  echo "- python3: $(python3 --version 2>&1)"
  echo "- note: shared-vCPU machines are noisy; values are medians over ${REPS} runs (raw runs below)."
  echo

  echo "## Build"
  local build_ok=1
  if lake build >"$TMP/build.log" 2>&1; then
    echo "lake build: OK ($(grep -c '' "$TMP/build.log") log lines; tail below)"
    tail -3 "$TMP/build.log"
  else
    echo "lake build: FAILED — benchmark numbers below are not available."
    tail -20 "$TMP/build.log"
    build_ok=0
  fi
  echo

  # ── correctness suites first: no table for code that failed its vectors ──────────────
  echo "## Correctness suites (tests/run_*.sh)"
  : >"$TMP/suites.txt"
  local suites_failed=0
  if [ "${BENCH_SUITES:-1}" = 1 ] && [ "$build_ok" = 1 ]; then
    python3 -c "import nacl" 2>/dev/null || echo "note: PyNaCl missing -> libsodium oracle/baseline rows unavailable (pip install pynacl)"
    python3 -c "import cryptography" 2>/dev/null || echo "note: pyca/cryptography missing -> run_p2_crypto's oracle cannot generate vectors, that suite will FAIL on the oracle, not on lsc (pip install cryptography)"
    local s rc
    for s in run_effects run_closures run_arrays run_sha run_ed25519 run_p2_crypto run_quic run_gossip run_simd run_vote run_tower run_init run_switch run_shred; do
      echo "### tests/$s.sh"
      timeout 1800 bash "tests/$s.sh" >"$TMP/$s.log" 2>&1; rc=$?
      if [ "$rc" -eq 0 ]; then
        echo "$s PASS" >>"$TMP/suites.txt"; echo "$s: PASS"
      else
        echo "$s FAIL" >>"$TMP/suites.txt"; echo "$s: FAIL (exit $rc)"; suites_failed=1
      fi
      grep -E '^(PASS|FAIL|INFO)' "$TMP/$s.log" || true
      echo
    done
  else
    echo "(skipped: BENCH_SUITES=0 or build failed)"
    echo "all SKIPPED" >>"$TMP/suites.txt"
  fi

  # ── benchmarks ───────────────────────────────────────────────────────────────────────
  echo "## Benchmarks (raw runs)"
  if [ "$build_ok" = 1 ]; then
    local L=./.lake/build/bin/lsc CR="prog/crypto"
    python3 scripts/gen_sha2.py >/dev/null 2>&1 || true
    python3 scripts/gen_sha256x8.py >/dev/null 2>&1 || true
    python3 scripts/gen_ed25519.py >/dev/null 2>&1 || true
    $L build out/bench_sha prog/pp_lib.lean $CR/util.lean $CR/sha2_compress.lean $CR/sha256ni.lean $CR/sha2.lean $CR/bench_sha.lean >/dev/null 2>&1
    $L build out/bench_x8  prog/pp_lib.lean $CR/util.lean $CR/sha2_compress.lean $CR/sha256ni.lean $CR/sha2.lean $CR/sha256x8_gen.lean $CR/sha256x8.lean $CR/bench_x8.lean >/dev/null 2>&1
    $L build out/bench_ed  prog/pp_lib.lean $CR/util.lean $CR/sha2_compress.lean $CR/sha256ni.lean $CR/sha2.lean $CR/ed25519_gen.lean $CR/ed25519.lean $CR/bench_ed.lean >/dev/null 2>&1
    $L build out/bench_p2  prog/pp_lib.lean $CR/util.lean $CR/sha2_compress.lean $CR/sha256ni.lean $CR/sha2.lean $CR/ed25519_gen.lean $CR/ed25519.lean $CR/aesgcm.lean $CR/x25519.lean $CR/hkdf.lean $CR/bench_p2.lean >/dev/null 2>&1
    $L build out/live_ring prog/pp_lib.lean demo/prog/live_io.lean demo/prog/live_ring.lean >/dev/null 2>&1
    if command -v gcc >/dev/null; then gcc -O2 -o out/ring_live_c demo/c/ring_live.c 2>/dev/null || echo "note: gcc C ring baseline failed to build"; fi
    python3 scripts/ed_vectors_bin.py 2>/dev/null | head -c 137 >"$TMP/ed1.bin"

    local i
    for i in $(seq 1 "$REPS"); do
      echo "--- lsc run $i ---"
      timeout 600 ./out/bench_sha 2>/dev/null | tee -a "$TMP/lsc_sha.txt"
      timeout 600 ./out/bench_x8  2>/dev/null | tee -a "$TMP/lsc_x8.txt"
      timeout 600 ./out/bench_ed  <"$TMP/ed1.bin" 2>/dev/null | tee -a "$TMP/lsc_ed.txt"
      timeout 600 ./out/bench_p2  2>/dev/null | tee -a "$TMP/lsc_p2.txt"
    done

    echo "--- IPC ring (lsc live_ring vs gcc -O2 ring_live_c, same protocol/output) ---"
    # live_ring stdin config: kind spin fx n_per_batch n_batches cpuA cpuB  (demo/server.py)
    ring_lsc() { python3 -c "import struct,sys; sys.stdout.buffer.write(struct.pack('<7Q', $1, $2, $3, $4, $5, $CPUA, $CPUB))" | timeout 300 ./out/live_ring >"$6" 2>/dev/null; grep -E '^(PP|ST)' "$6" || true; }
    ring_c()   { timeout 300 ./out/ring_live_c "$1" "$2" "$3" "$4" "$5" "$CPUA" "$CPUB" "$6" >"$7" 2>/dev/null; grep -E '^(PP|ST)' "$7" || true; }
    # kind 0=pingpong 1=stream; modes: busy (0,0), futex (0,1), hybrid (4096,1) — as in demo/server.py
    ring_lsc 0 0 0 150000 3 "$TMP/ipc_lsc_pp_busy.txt"
    ring_lsc 1 0 0 4000000 2 "$TMP/ipc_lsc_st_busy.txt"
    ring_lsc 1 0 1 300000 3 "$TMP/ipc_lsc_st_futex.txt"
    ring_lsc 1 4096 1 700000 3 "$TMP/ipc_lsc_st_hybrid.txt"
    if [ -x out/ring_live_c ]; then
      ring_c 0 0 0 150000 3 0 "$TMP/ipc_c_pp_busy.txt"
      ring_c 0 0 0 150000 3 1 "$TMP/ipc_cc_pp_busy.txt"
      ring_c 1 0 0 4000000 2 0 "$TMP/ipc_c_st_busy.txt"
      ring_c 1 0 0 4000000 2 1 "$TMP/ipc_cc_st_busy.txt"
      ring_c 1 0 1 300000 3 0 "$TMP/ipc_c_st_futex.txt"
      ring_c 1 4096 1 700000 3 0 "$TMP/ipc_c_st_hybrid.txt"
    else
      echo "note: C ring baseline not available (gcc missing or build failed)"
    fi
    echo
    echo "--- baselines (openssl / libsodium, measured in scripts/bench_table.py) ---"
  else
    echo "(skipped: build failed)"
  fi
  echo

  # ── the one paste-ready table ────────────────────────────────────────────────────────
  if [ "$suites_failed" = 1 ]; then
    echo "## ⚠️ CORRECTNESS FAILURES — at least one vector suite FAILED (see above)."
    echo "## ⚠️ The numbers below were measured on code that did not pass all its vectors. Do not quote them."
    echo
  fi
  echo "<!-- BENCH-TABLE-START -->"
  BENCH_TMP="$TMP" BENCH_REPS="$REPS" BENCH_DATE="$DATE" \
  BENCH_COMMIT="$(git rev-parse --short HEAD 2>/dev/null || echo unknown)" \
  BENCH_CPU_LABEL="$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ *//') (${NCPU} vCPUs)" \
    python3 scripts/bench_table.py || echo "| (table generation failed — see raw output above) |"
  echo "<!-- BENCH-TABLE-END -->"
  echo
  echo "total wall time: $((SECONDS - t_start)) s"
}

NCPU="$(nproc 2>/dev/null || echo 1)"
if [ "$NCPU" -ge 4 ]; then CPUA=2; CPUB=3; elif [ "$NCPU" -ge 2 ]; then CPUA=0; CPUB=1; else CPUA=0; CPUB=0; fi
SIMD="$(grep -m1 '^flags' /proc/cpuinfo 2>/dev/null | tr ' ' '\n' | grep -E '^(sse4_2|avx|avx2|avx512f|avx512ifma|avx512bw|avx512vl|sha_ni|aes|vaes|vpclmulqdq|bmi2|adx)$' | sort -u | tr '\n' ' ')"

main 2>&1 | tee "$RAW"
echo "bench.sh: full raw output saved to $RAW"
