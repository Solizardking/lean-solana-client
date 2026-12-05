# SPEED-LEDGER — lsc build-speed workstream (branch `slim-prove-speed`, 2026-11-29)

## Honest headline

**lsc's own compiler passes are not the problem.** On every target measured, ~95% of
wall time is the **Lean frontend** (elaboration + LCNF compilation of the `prog/`/`rt/`
sources, which this workstream was not allowed to touch). The inliner, register
allocator, codegen and effect checker together cost milliseconds to ~1.5 s.

One change was kept, with measured evidence:

| Change | Measured effect |
|---|---|
| Disable linters in the frontend options (`Lsc/Dump.lean`) | **−0.57 s CPU (paired median, ≈ −8%) on the SHA-vectors build**; no measurable change on the sha_x8 stress build; **compiled outputs byte-identical** |

Everything else indicted by profiling lives in `prog/` elaboration, out of scope here.
Final wall-clock factors are at the bottom — read the noise caveat first.

## Measurement environment / noise caveat

Shared, throttled VM (1.5 shared vCPU, 4 vCPUs online, AMD EPYC 9D25). Wall-clock
times for identical commands varied by ±40% run-to-run during this session (e.g. the
same sha_x8 build: 17.8 s … 30.2 s). Decisions were therefore made on **paired,
interleaved A/B runs measured in child CPU time** (`ru_utime + ru_stime`), which was
far more stable, plus Lean's own profiler categories. Wall medians (3 runs) are
reported for the record, but small wall deltas are **not** claimed as speedups.

## Step 1 — Baselines (before any change)

All with `export PATH="$HOME/.elan/bin:$PATH"`, median of 3 wall-clock runs.

| # | Target | Exact command | Runs (s) | Median |
|---|---|---|---|---|
| a | `lake build` (incremental, no-op) | `time lake build` | 8.15, 2.70, 1.78 | **2.70 s** |
| b | gossip program | `./.lake/build/bin/lsc build out/gossip prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean prog/gossip/strdata.lean prog/gossip/net.lean prog/gossip/wire.lean prog/gossip/gossip.lean` (README "Gossip client") | 11.73, 9.16, 20.62 | **11.73 s** |
| c | SHA x8 stress build (the `sha_x8` build line from `tests/run_sha.sh`, incl. the 3,693-line generated `prog/crypto/sha256x8_gen.lean`) | `./.lake/build/bin/lsc build out/shax8 prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/sha256x8_gen.lean prog/crypto/sha256x8.lean tests/crypto/sha_x8.lean` (after `python3 scripts/gen_sha256x8.py`) | 24.37, 30.19, 21.16 | **24.37 s** |

(d) Parallel bench: `evidence/bench-2026-11-29.txt` (a `BENCH_SUITES=0` `bench.sh`
run, 2026-11-29T20:27Z, commit 415781b) was present and was **not** re-run. Its
crypto numbers, for reference: ed25519 verify 1491/s, sign 1340/s;
aes128gcm_seal_1200B 186 MB/s; x25519 1750 ops/s; hkdf_expand_label 483207/s.
(These are *compiled-program* runtime numbers, unrelated to compile time.)

## Step 2 — Profiling: where the time actually goes

Method: temporary `IO.monoMsNow` stage timers added to `Main.lean`'s build path
(frontend / effects / boxed+inline / codegen), run, then **removed** (final tree has
no instrumentation; `git diff` shows only `Lsc/Dump.lean`).

Stage breakdown (single runs in a loaded window; proportions are the signal):

| Stage | sha_x8 (441 decls) | gossip (789 decls) | sha-vectors (367 decls) |
|---|---|---|---|
| read sources (`String ++` concat) | ≤ 8 ms | ≤ 8 ms | 1–8 ms |
| **Lean frontend (`frontendEnv`)** | **31.5–32.0 s** | **24.2 s** | **13.1 s** |
| effect checker (`checkLCNF` + `checkIRDecls`) | 1.3–1.9 s | 0.81 s | 0.63 s |
| boxed wrappers + inliner | 4–7 ms | 14 ms | 3 ms |
| codegen (`compileProgram`) | 17–21 ms | 551 ms | 42 ms |

Lean's own profiler (`set_option profiler true`, `lean` CLI on the concatenated
SHA-vectors module) attributes the frontend time (cumulative over commands):

| Category | Cumulative |
|---|---|
| elaboration | 9.95 s |
| — of which typeclass inference | 2.81 s |
| compilation (LCNF base / mono / impure) | 1.64 / 0.91 / 0.31 s |
| linting | 1.04 s |
| parsing | 1.09 s |
| kernel type checking | 0.16 s |

### Suspects checked and cleared (with evidence)

- **Inliner fixpoint** (`Lsc/Inline.lean`): 3–14 ms per build. Not a factor.
- **Linear-scan regalloc / `scanDefs`** (inside codegen): codegen total is
  17–551 ms even for the 789-decl module. Not a factor.
- **`readSources` quadratic `String ++`** (`Main.lean`): total read time 1–8 ms for
  ~350 KB of source. Not a factor.
- **Effect checker token chains** (`Lsc/Effects.lean`): 0.6–1.9 s (~5%). Real but
  small; the only lever found (restricting `checkLCNF` to fewer decls) would weaken
  a safety check — rejected, see below.
- **The generated x8 file is not uniquely pathological**: even the small
  SHA-vectors set pays 13 s of frontend. Cost scales with total `prog/` source,
  i.e. it is ordinary Lean elaboration/typeclass-inference/LCNF cost of the
  *program sources*, not an lsc pathology.

**Indictment: ≥ 90% of every lsc build is Lean frontend elaboration of the
`prog/` + `rt/` sources.** From `Lsc/*.lean` / `Main.lean`, the only reachable
lever on that cost is the options handed to `Lean.Elab.runFrontend` in
`Lsc/Dump.lean` (`frontendEnv`).

## Step 3 — Changes

### KEPT: disable linters for the program frontend — `Lsc/Dump.lean`

```lean
let opts : Options := ({} : Options).setBool `linter.all false
```

Linters only emit warnings; lsc never reads frontend warnings and they cannot
fail a build, so the produced environment/IR is unaffected — confirmed directly:
`out/shav` and `out/shax8` built with and without the change are **byte-identical**
(sha256 `d25cf2a7…` and `aa68fa4e…` respectively, both variants).

Measured evidence:

- Lean profiler, SHA-vectors module: linting category **1.04 s → 0.14 s**.
- Paired interleaved A/B, CPU time, SHA-vectors build, 5 pairs:
  A (linters on) median **6.91 s CPU**, B (off) median **6.34 s CPU**;
  paired diffs (B−A): −1.35, +0.16, −0.57, −1.04, +0.03 → **paired median −0.57 s ≈ −8%**.
- Paired interleaved A/B, CPU time, sha_x8 build, 3 pairs:
  A median 17.57 s, B median 17.46 s; paired diffs +1.14, −1.55, +0.66 →
  **no measurable change** (linting is a smaller share of the x8 frontend, and the
  residual noise is ±1.5 s CPU).

### REJECTED / reverted

- **`elab.async` frontend option** — does not exist in Lean v4.36.0
  (`set_option` errors "Unknown option `elab.async`"; `runFrontend` rejects it).
  Early CLI numbers suggesting a large win were machine noise — exactly why the
  paired A/B protocol was used for the real candidate.
- **Restricting `checkLCNF`'s declaration set** to cut the ~5% effect-check cost —
  would weaken the effect-safety check. Not done.
- **Source-hash output caching in `Main.lean`** (skip the frontend when inputs are
  unchanged) — would be the largest possible win for repeated identical builds,
  but cache invalidation against an actively developed compiler (any `Lsc/*.lean`
  edit must invalidate) makes it a stale-output footgun, not a small
  semantics-preserving change. Not done; recommended as a separate, carefully
  designed step if compile time becomes the bottleneck.
- `readSources` → `String.join`: read time measured at 1–8 ms total; no measurable
  headroom, not changed.

## Verification (after the kept change)

- `lake build` — **pass** (26 jobs).
- `tests/run_effects.sh` — **pass** (all bad-program rejections + good programs).
- `tests/run_sha.sh` — **pass**: FIPS vectors 16/16 in default / `--no-ra` /
  `--no-inline`; sweep 602/602 vs hashlib; AVX2 8-way 88/88 in default / `--no-ra`.
- `tests/run_quic.sh` — **pass**: RFC 9001 A.1–A.3, 16/16 lines in default /
  `--no-ra` / `--no-inline`.
- Output equivalence: `shav` and `shax8` binaries byte-identical before/after.

## Final numbers (wall clock, median of 3, shipped binary)

| Target | Baseline median | Final median | Honest factor |
|---|---|---|---|
| `lake build` (no-op incremental) | 2.70 s | 0.82 s | **No claim** — no-op time is cache/noise-dominated; nothing in scope affects it |
| gossip build | 11.73 s | 10.21 s | ×1.15 wall, **within noise**; CPU-paired evidence supports only the small lint saving above |
| sha_x8 build | 24.37 s | 25.25 s | **×0.97 — no improvement found** for the stress build |
| SHA-vectors build (CPU, paired A/B) | 6.91 s CPU | 6.34 s CPU | **×1.09 CPU** — the one measured, kept win |

## Bottom line

- The compile-time problem is Lean elaborating the program sources (~95% of every
  build, typeclass inference the largest single sub-cost). No change confined to
  `Lsc/*.lean` / `Main.lean` can move that materially; the honest levers are
  (a) program-source changes (out of scope here), or (b) a properly designed
  frontend-result cache (rejected above as not-small/not-safe-by-default).
- Kept: linters off in `frontendEnv` — small, measured, output-identical.
- Final tree diff: `Lsc/Dump.lean` only (+3/−1, incl. comment). Nothing pushed.
