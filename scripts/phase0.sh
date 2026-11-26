#!/usr/bin/env bash
# Reproduce Phase 0. Product path: Lean frontend -> Lean.IR -> lsc (Lean) -> x86-64 bytes -> static ELF.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
lake build                                   # builds the lsc compiler tool (bootstrap, see PHASE0.md)
mkdir -p out
./.lake/build/bin/lsc build out/t1 prog/t1.lean
./.lake/build/bin/lsc build out/pingpong prog/pp_lib.lean prog/pingpong.lean
./out/t1; echo "t1 exit=$? (expect 42)" || true
file out/pingpong; ldd out/pingpong || true
./out/pingpong
