# Slim Loop — lean-solana-client (branch `slim-loop-2`)

> **⚠️ NOTHING HERE WAS VERIFIED. NO PROOFS WERE RUN.**
> No `lake build`, `lake env lean`, `lean`, or any elaboration/proof check was
> executed at any point in this loop, per the loop's orders. Every cut below is
> **textual only** and may break compilation or proofs. The numbers are line
> counts (`wc -l` / `git diff --stat`), not build results. **Verification is a
> separate step the dev must order** (e.g. `lake build` + the test run scripts)
> before any of this is trusted, merged, or published. No speed claim is made
> anywhere in this report — speed cannot be measured without building.

## Scope

- Base: `slim-prove-speed` at `de5b992` (the 2026-11-29 slim/prove/speed pass:
  9.3% cut, ~×1.09 speed, 81 theorems — those numbers are from THAT pass's
  verified run, not this loop).
- Worktree: `~/workspace/lean-slim-loop-wt`, branch `slim-loop-2`. Never pushed.
  The main tree (`~/workspace/lean-solana-client`, branch `poc-attestations`,
  dirty) was never touched.
- In scope: `Lsc/`, `tests/`, `proofs/`, `bench/`/`scripts/` only.
  Untouched by rule: `Poc/*.lean`, `poc/web/`, docs, report `.md` files.
- Metric: total Lean LOC in scope, `git ls-files 'Lsc/*.lean'
  'Lsc/**/*.lean' 'tests/*.lean' 'tests/**/*.lean' 'proofs/*.lean'
  'proofs/**/*.lean'` piped to `wc -l` (tracked files + new `tests/report.lean`).

## Scorecard

| | LOC | Δ lines | Δ % |
|---|---|---|---|
| Baseline (`de5b992`) | 4,650 | — | — |
| Round 1 (`8a4c98b`) | 4,572 | −78 | −1.68% |
| Round 2 (`18d9730`) | 4,548 | −24 | −0.52% |
| **Final** | **4,548** | **−102** | **−2.19%** |

Loop stopped after round 2: round 2 yielded 0.52% (< 1% stop threshold).
No round 3 was attempted.

## Round 1 — `8a4c98b` (−78 lines)

**Codegen factoring (`Lsc/Codegen.lean`, −12 net).**
- New `litArg` helper (7 lines + doc): the literal-immediate extraction
  `match ys[i]! with | .var v => match f.consts.get? v.idx …` appeared
  verbatim at 8 sites in `lowerSimdNew` / `lowerIntrinsic` (ys[2]/ys[3],
  "shift"/"imm" messages). All 8 replaced with `litArg f c ys i "…"`. The
  helper reproduces the exact fail messages, so behavior is identical.
  Net −8.
- New `truncTo` local in `lowerBuiltin`: the three `toUInt8/16/32` arms
  collapsed to one line. Net −1.
- New `shrTrunc` local in `lowerNat`: the three `toUInt8/16/32` arms
  (untag + truncate) collapsed to one line. Net −1.
- Deleted `leStr` (1 line + blank): defined at the end of the file, zero
  references anywhere in the repo (direct grep). Dead code. (Note:
  `Lsc/Elf.lean` has its own identical-looking `le`; that one is live
  and was left alone.)

**`Lsc/X64.lean` (−1).** `push`/`pop` (3 lines each, differing only in the
opcode base 0x50/0x58) factored through a `pushPop` helper.

**`open … in` consolidation, 7 uniform test files (−26).** In each file every
top-level def already carried the identical `open … in` prefix and no def
lacked it, so one file-level `open` is exactly equivalent:
- `tests/props/quic_props.lean`: 15× `open LSC PP QC in` → 1 (−14)
- `tests/props/compiler_props.lean`: 7× `open LSC PP in` → 1 (−6)
- `tests/crypto/kdf_vectors.lean`: 3× `open LSC PP in` → 1 (−2)
- `tests/quic/fuzz_frames.lean`: 2× `open LSC PP QC in` → 1 (−1)
- `tests/crypto/gcm_vectors.lean`: 2× `open LSC PP in` → 1 (−1)
- `tests/crypto/ed_strict.lean`: 2× `open LSC PP in` → 1 (−1)
- `tests/crypto/ed_fmul.lean`: 2× `open LSC PP CU Ed in` → 1 (−1)

**Shared `report` (`tests/report.lean`, −43 net).** The 10-line `report`
PASS/FAIL def was byte-identical in 5 test-vectors files
(`tests/gossip/vectors.lean`, `tests/solana/{init,switch,tower,}vectors.lean`).
Moved once into new `tests/report.lean` (11 lines incl. header comment),
deleted from all 5 files, and added `tests/report.lean` to the 5 run
scripts' `lsc build` lines immediately before the vectors file
(`run_vote.sh`, `run_gossip.sh`, `run_init.sh`, `run_switch.sh`,
`run_tower.sh`). Verified: no other `report` definition or mention exists
in any of the 5 programs' file lists or in `rt/`; `writeStr` is a
root-namespace extern, so the shared file needs no `open`. The call sites
are unchanged (same separate-function call pattern, same concatenated-module
semantics). `tests/props/quic_props.lean`'s different bad-count `report`
was left alone.

## Round 2 — `18d9730` (−24 lines)

**Shared `vCmp` (`tests/report.lean`, −20 net).** The 6-line byte-compare
`partial def vCmp` was byte-identical (same md5) in the 4 solana vectors
files. Moved into `tests/report.lean` (already on all 4 build lines from
round 1 — no script changes needed), deleted from the 4 files. Verified:
no `vCmp` mention anywhere else in those programs' file lists. Same
separate-function call pattern as before; no structural change.

**`tests/props/ed_strict_props.lean` opens (−4).** All 5 defs carried
`open LSC PP Ed in` (one "missing" prefix in the survey was a multi-line
doc comment fooling the checker) → one file-level `open LSC PP Ed`.

## What was surveyed and deliberately skipped

- **Theorems are the product, not dead code.** A reference-count scan
  flagged ~90 theorems in `proofs/` as "unreferenced" — that is expected;
  the invariant ledger counts them (81 theorems on the slim branch). None
  were touched. No theorem statement was changed anywhere.
- **`feeAfter_mono` / `curve_mono` / `quoteOut_mono` duplicated between
  `proofs/AmmInvariants.lean` and `proofs/SwapInvariants.lean`** (~35
  lines). Deleting one copy would require the other file to `import` the
  first module and re-qualify references, and the proofs build invocation
  would have to resolve that import — none of that is verifiable without
  running the build. Skipped as too risky for this loop.
- **WireShims shared `hv'` step** (`v / 128 < 128 ^ fuel` derivation,
  identical 5-line block in `svDec_svEncF` and `svEncF_canonical`):
  factoring it into a helper lemma nets 0 lines once the helper is written.
  Skipped.
- **Props tail** (`printU64 total` / `writeStr "\n"` / `after w …`, 3 lines
  in each of the 3 props mains): factoring nets +2 lines. Skipped.
- **`lsc_main` buffer-allocation preamble** (8 `bytesAlloc`/`bytesPtr`
  lines, identical in 3 vectors files): factoring into an `allocBufs`
  helper nets ~−11 but changes effect-checker-visible structure (inline
  lets → function call). Skipped as risky without running the checker.
- **Non-uniform `open` files** (`tests/crypto/ed_vectors.lean`,
  `tests/crypto/sha_x8.lean`, `tests/crypto/sha_sweep.lean`,
  `tests/props/ed_strict_props.lean` was uniform after all — done):
  different defs carry different open lists; a file-level union open would
  widen name resolution for some defs. Skipped.
- **Doc comments and the WireShims header** explaining the shim gap: load-
  bearing documentation for the ledger. Never cut.
- **Generated files** (`tests/*/expected*.lean`, `prog/gossip/strdata.lean`):
  overwritten by their generator scripts. Never edited.
- **`scripts/`**: out of the Lean-LOC metric; not surveyed for cuts.

## Commits (branch `slim-loop-2`, unpushed)

- `8a4c98b` slim loop r1: litArg/trunc helpers, pushPop, open consolidation, shared report (−78 lines)
- `18d9730` slim loop r2: shared vCmp in tests/report.lean, ed_strict_props open consolidation (−24 lines)
- (this report — see `git log`)

## Verification status — read before acting

- **NOT VERIFIED.** Nothing was compiled, elaborated, or proved. The cuts
  are textual factorings chosen to be behavior-preserving, but that is an
  eyeball judgment, not a check.
- Suggested verification (dev order required — do not run unasked):
  `lake build` in the worktree, then the affected run scripts
  (`tests/run_vote.sh`, `run_gossip.sh`, `run_init.sh`, `run_switch.sh`,
  `run_tower.sh`, `tests/props/run_props.sh`) plus a full `lake build`
  for the `Lsc` lib changes.
- Do not merge `slim-loop-2` into `slim-prove-speed` or `master` until
  that verification passes.
