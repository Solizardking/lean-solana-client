# Slim / Prove / Speed — hardening pass report

Branch: `slim-prove-speed` (off master `415781b`). **Not pushed** — local only,
per instructions. The public repo `Solizardking/solana-lean` was not touched.
Date: 2026-11-29. Toolchain: leanprover/lean4:v4.36.0.

## 0. Headline (honest version)

| Order | Result |
|---|---|
| Delete half the codebase | **1,623 of 17,456 tracked Lean LOC removed (9.3%)**, all verified safe. 50% was **not reachable** without deleting live code or the evidence trail — see §2 for the exact accounting of what blocks it. |
| 100× faster | **Not achieved, and not close — honestly measured.** Profiling shows ~95% of every lsc build is the Lean frontend elaborating `prog/` sources, which was outside the permitted edit scope; lsc's own passes are ≤5%. One real in-scope win landed: linters disabled in the frontend options, **≈×1.09 CPU** on the SHA-vectors build class, flat on the stress build, outputs byte-identical. No 100× exists in scope; see §3. |
| Every fixed bug → property test | **23 distinct historical bugs mined; 13 now have new passing property/regression tests, 5 were already covered, 5 are untestable with concrete reasons.** Full ledger: `tests/props/BUG-LEDGER.md`; suite re-run by the coordinator: exit 0. See §4. |
| All implicit invariants proved or counterexampled | **81 theorems proved kernel-checked (69 over `Poc.*` source, 12 over labelled wire shims), 26 invariants refuted with concrete counterexamples, 16 OPEN with reasons, zero `sorry`.** One disclosed exception: a single X402 theorem uses `native_decide`. Full ledger: `proofs/INVARIANT-LEDGER.md`. See §5. |

## 1. Baseline vs final

### LOC by area (tracked `.lean` files, `git ls-files '*.lean' | xargs wc -l`)

| Area | Baseline (master 415781b) | Final | Δ |
|---|---:|---:|---:|
| `Lsc/` (compiler) | 1,687 | 1,689 | +2 (the §3 change) |
| `Poc/` (PoC apps) | 2,009 | 2,009 | 0 |
| `rt/` (runtime) | 365 | 365 | 0 |
| `Main.lean` | 46 | 46 | 0 |
| `prog/` (client programs) | 10,130 | 10,130 | 0 |
| `tests/` (pre-existing) | 2,747 | 1,124 | **−1,623** |
| `tests/props/` (new, §4) | 0 | 462 | +462 |
| `demo/` + `evidence/` harness | 435 | 435 | 0 |
| `proofs/` (new, §5) | 0 | 1,375 | +1,375 |
| **Total tracked Lean LOC** | **17,456** | **17,672** | +216 net |

Read the net correctly: pre-existing code shrank 17,456 → 15,833 (−9.3%); the
branch then *adds* 1,837 lines of new verification code (proofs + property tests)
that orders 3 and 4 themselves required.

### Build

- Baseline: `lake build` — **OK, 30 s** (26 jobs, one namespace note), command:
  `export PATH="$HOME/.elan/bin:$PATH" && lake build`
- Final: `lake build` — **OK** (26 jobs; 2 s no-op incremental after the branch's
  builds, 30 s at baseline recon with cold jobs).

### Benchmark baseline (master code, this VM, 2026-11-29)

Command: `BENCH_SUITES=0 BENCH_REPS=1 ./bench.sh` (raw: `evidence/bench-2026-11-29.txt`).
Machine: AMD EPYC 9D25, 4 vCPUs (differs from README's 8-vCPU session; numbers are
same-machine/same-run only).

| Benchmark | lsc baseline |
|---|---|
| ed25519 verify | 1,491 /s (libsodium 11,746 /s) |
| ed25519 sign | 1,340 /s (libsodium 32,206 /s) |
| AES-128-GCM seal, 1,200 B | 186 MB/s (openssl 5,468 MB/s) |
| X25519 | 1,750 /s (openssl 14,557 /s) |
| HKDF-Expand-Label | 483,207 /s |
| IPC ping-pong RTT p50, busy-poll | 361 ns (C cached-idx 260 ns) |
| IPC stream, busy-poll | 73.6 ns/msg (C cached-idx 14.3 ns/msg) |
| IPC stream, futex only | 723.2 ns/msg (C 637.3 ns/msg) |
| IPC stream, hybrid | 389.2 ns/msg (C 280.0 ns/msg) |

SHA-256 rows were "not available" in this run because `BENCH_SUITES=0` skips building
the SHA bench programs; the SHA numbers of record remain the PHASE1/live-demo ones.

Final benchmark: the only code change affecting compiled output paths is the
frontend-options change in `Lsc/Dump.lean`, which does not alter generated IR —
compiled outputs were verified **byte-identical** (sha256 of the SHA test binaries
before/after). Runtime numbers are therefore unchanged by construction; the
compile-time effect is in §3. A full `./bench.sh` (all suites + benchmarks) was
run as the final gate — results in §6.

## 2. Deletion ledger

### Cut 1 — regenerated expected-vector fixtures: −1,623 LOC (commit `bc8ea36`)

`tests/run_{tower,vote,init,switch,gossip}.sh` each regenerate their expected-vector
file from `scripts/gen_*.py` (`python3 scripts/gen_X.py > tests/.../expected*.lean`)
**before** compiling against it, on every run. The checked-in copies were therefore
pure redundancy — a second source of truth that could only drift.

| File | LOC |
|---|---:|
| tests/solana/tower_expected.lean | 1,156 |
| tests/solana/expected_agave.lean | 161 |
| tests/solana/init_expected.lean | 105 |
| tests/solana/expected.lean | 89 |
| tests/solana/switch_expected.lean | 58 |
| tests/gossip/expected.lean | 54 |

The six paths were added to `.gitignore` so the regenerated outputs stay untracked.
Verified after deletion: `bash tests/run_tower.sh` → **PASS 9/9**, exit 0 (fixture
regenerated on disk, invisible to git). Full-suite confirmation in §6.

### Audited and deliberately NOT cut (with reasons)

- **`prog/` generated code — 5,157 LOC (29.5% of all Lean LOC)**: `sha256x8_gen.lean`
  (3,693), `sha2_compress.lean` (813), `ed25519_gen.lean` (556), `gossip/strdata.lean`
  (45), `quic/cert_gen.lean` (50). All carry "GENERATED by scripts/gen_*.py" headers
  and all are **load-bearing inputs** to lsc builds across the test runners, README
  commands and the demo. Unlike the test fixtures, no runner regenerates them, and
  the demo's cloud image checks prebuilt ELFs byte-for-byte against them. Removing
  them from git would require rewiring every lsc invocation to regenerate first —
  a change to the build contract of the core crypto code that cannot be verified
  to the "nothing breaks" gate within this pass. This is the single largest block
  against 50%.
- **Hand-written `prog/` (4,973 LOC), `Lsc/` (1,687), `rt/` (365), `Poc/` (2,009)**:
  a full reachability sweep (every tracked file's basename grepped against all
  `.sh`/`.py`/`.md`/`.lean`/`.html` references, plus glob-referenced test dirs
  checked by hand) found **no dead files**. Every module is named by at least one
  test runner, the README, bench.sh, demo/, or the lakefile. Duplicate-definition
  scan across prog/+rt/ found only namespace-separated namesakes
  (`copyBytes`, `expandLoop`, `ladder`), not duplicated implementations.
- **`evidence/`** (raw run transcripts, the competitor harness under
  `evidence/competitive/mtd_harness/`, `c-baseline-throwaway/pp.c`): this is the
  repo's receipt trail — PHASE docs cite these files by path for the published
  numbers. Deleting them would falsify the audit trail, not slim the product.
- **`poc/web/*.html`**: the five PoC pages share copy-pasted JS/CSS, but
  `poc/web/perps.html` is byte-identical to the page live at
  clawdcompute.us/lean/poc/perps; deduplicating the web layer changes live bytes
  and breaks the verified-mirror discipline. Blocked by the live contract.
- **`prog/t1.lean`** (10 LOC): the Phase-0 smoke program; referenced by PHASE0.md
  and `scripts/phase0.sh`. Historical, tiny, and still runnable — kept.

**Why 50% was not reachable:** of 17,456 baseline LOC, ~5,157 is generated-but-
load-bearing, ~9,034 is hand-written and fully reachable, ~1,642 is test code
(after the fixture cut), and the rest is demo/evidence harness code whose deletion
would break the demo or the receipts. The only way to reach ~8,700 deleted lines
would have been deleting live compiler/client code or the evidence trail — i.e.
breaking things, which the gate forbids. Real number landed: **1,623 LOC (9.3%)**,
plus the structural fix (gitignore) that stops the redundancy from regrowing.

## 3. Speed ledger

Full detail: `docs/SPEED-LEDGER.md`. Method: stage instrumentation in `Main.lean`
(removed after measuring), Lean profiler attribution, and paired interleaved
CPU-time A/B runs — this VM is a throttled shared vCPU with ±40% wall-clock
variance, so decisions were made on paired CPU time, not wall clock.

### Where the time actually goes (per lsc build)

| Stage | sha_x8 stress build | gossip build |
|---|---:|---:|
| Lean frontend (elaborate + LCNF-compile `prog/`+`rt/` sources) | 31.5–32.0 s of ~34 s (**~95%**) | 24.2 s |
| Effect checker (`checkLCNF`+`checkIRDecls`) | 0.6–1.9 s (~5%) | ~5% |
| Codegen | 17–551 ms | — |
| Inliner | 3–14 ms | — |
| Source reading (`readSources`) | 1–8 ms | — |

Lean's profiler attributes the frontend cost mainly to elaboration (9.95 s
cumulative on the SHA module), of which typeclass inference is 2.81 s. Every
named suspect from the task brief — inliner fixpoint, linear-scan regalloc,
`String ++` accumulation in `readSources`, effect-checker token chains — was
measured and **cleared**. The cost lives in the `prog/` sources themselves
(elaborating 3,693 lines of generated SHA code, etc.), which the workstream's
edit scope (`Lsc/` + `Main.lean` only) excluded.

### Baselines (wall, median of 3, pre-change)

- `lake build` no-op incremental: 2.70 s
- gossip build (README command): 11.73 s
- sha_x8 stress build: 24.37 s

### Change landed (commit `498346f`) — ≈×1.09 on one build class, flat on another

`Lsc/Dump.lean`: `runFrontend` options now set `linter.all false`. Linters only
produce warnings, which lsc never reads. Profiler linting category: 1.04 s →
0.14 s. Paired CPU-time A/B on the SHA-vectors build: 6.91 s → 6.34 s median
(**−0.57 s, ≈×1.09**). On the sha_x8 stress build the A/B was flat within noise
(final wall 25.25 s vs 24.37 s baseline, ×0.97 — **no improvement found there**).
Compiled outputs verified byte-identical (sha256) before/after.

### Rejected, with reasons (in the ledger)

- `elab.async`: the option does not exist in Lean v4.36.0; early CLI numbers
  suggesting a big win were machine noise, caught by the A/B protocol.
- Restricting `checkLCNF`'s declaration set: would weaken the effect-safety
  check to save ≤5% — a safety-for-speed trade, refused.
- Source-hash frontend caching in `Main.lean`: the largest potential win for
  repeated builds, but invalidation against an actively developed compiler is
  a stale-output footgun, not a small safe change. Flagged as a possible
  separate, carefully-designed step.

### The honest factor

**100× was not achieved on any axis, and no in-scope path to it exists.**
Compile time is ~95% Lean-frontend elaboration of sources outside the edit
scope. Runtime (the §1 bench table) was not touched: the gaps there (ed25519
sign 24× behind libsodium, AES-GCM 29× behind openssl, busy-stream 5.15×
behind cached-index C) are codegen-quality research problems — the repo's own
PHASE docs track them as such — not slimming-pass fixes. Claiming otherwise
would be fabricating the number the order explicitly forbade fabricating.

## 4. Property-test ledger (fixed bugs → tests)

Full table: `tests/props/BUG-LEDGER.md` (every entry cites a real commit sha or
doc passage; recorded run output included). Runner:
`bash tests/props/run_props.sh` — coordinator re-run: **exit 0**, 20 PASS lines,
`total_bad=0` everywhere.

**23 distinct bugs mined** from full commit messages/diffs and the PHASE docs:

- **13 with new passing tests**, incl.: register-allocator folded-base liveness
  (3228e73); effect-checker jmp-token join points (59539e6, positive + negative
  tests); the QUIC parser-hardening family from fuzzing (7623448) — STREAM and
  CRYPTO length-past-packet-end, `off+n` wrap in onCrypto/onStream, ACK-span
  clamp to sent packet numbers, ACK range-count cap, unsent-pn RTT guard;
  PTO rearm on ACK (fc3f20a); syscall register clobber (d2d7444 / PHASE05 §2);
  split-ELF W^X layout (065bbe9, checked with readelf); and a strengthened
  verifyStrict property (0d5f9c0): the full 8×8 small-order A×R sweep, 64/64
  rejected, plus 32 in-Lean honest signatures — self-contained, no libsodium
  needed.
- **5 already covered** by existing tests (effect CSE/DCE hazards → tests/effects/;
  three gossip wire traps → tests/gossip/vectors.lean; SHA-NI REX-prefix →
  forced-mode vectors in run_sha.sh). Three of the new QUIC/ed tests also
  *strengthen* weaker existing coverage (the fuzzer only asserted no-crash);
  the ledger marks those NEW+COVERED.
- **5 untestable, with concrete reasons**: readAll ambiguity (ffe4f1a —
  compile-time name resolution; compilation itself is the check); RTT histogram
  clipping (af93cb8 — spans demo C/Lean constants and web-page rendering, no
  library function to test); 1-RTT key update (fc3f20a — needs a live quinn
  peer, this sandbox blocks UDP; conditionally covered by run_quic_interop.sh);
  swapped vote-fixture labels (40b5219 — static HTML text); ring-table CSS
  overflow (cf1f726 — visual only).

## 5. Invariant ledger

Full table: `proofs/INVARIANT-LEDGER.md` — every invariant with its statement,
the `file:line` where the code relies on it, and its status. All proof files
re-checked by the coordinator: `lake env lean proofs/<file>.lean` → **exit 0
for all six** (Amm 2 s, Perps 1 s, Swap 2 s, Airdrop 9 s, WireShims 2 s,
X402 57 s).

### PROVED — 81 theorems, zero sorry

- **69 over the actual `Poc.*` source** (imports, not restatements): AMM
  withdrawal conservation for *all* share counts including clamped burns and
  full-drain exactness; `quoteOut`/`quoteExactIn` monotonicity (the Swap
  router's binary search depended on this unstated premise); `bestOf` is
  genuinely maximal over its candidates; Perps margin bound and liq-estimate
  bracketing; tick monotonicity; Airdrop accounting identity for all lists.
- **12 over labelled shims** (`proofs/WireShims.lean`): Nat restatements of the
  `prog/` wire codecs for spec properties L9/L10/L13, with the shim-vs-source
  gap documented in the file header. Source-level L9/L10/L13 stay **OPEN** —
  the `prog/` functions are workspace-memory procedures over lsc intrinsics,
  exactly the blocker the Aristotle spec records; proving the shim and calling
  it the source would be faking it.

### COUNTEREXAMPLES — 26 refuted claims, 28 kernel-checked witnesses

The most consequential:

- **Perps**: balance reaches **−$10,000** — open a $10k 1× long at $100, move
  the mark to −$100 through the unvalidated `setPrice`, close for −$20,000
  PnL; liquidation is never enforced. Funding PnL is not antisymmetric in the
  rate (`fundingPnl .long (−1) 1 1 = 1 ≠ 0`; the rate sits inside floor
  division).
- **Airdrop**: the Merkle commitment binds only `amount mod 2^64` — amounts 0
  and 2^64 yield identical leaf and root while totals differ by 2^64, and
  `validList` accepts the 2^64 list.
- **X402**: a crafted payload paying 1 to `"attackerWallet"` with signature
  `"x"` is **accepted** (amount/payee/signature never checked — a documented
  stub, now pinned as a refuted invariant); the same header replays forever;
  duplicate `network` keys and base64 pad-bit malleability also accepted.
- **AMM**: `feeBps = 10001` makes a swap pay 0 out while the pool keeps the
  full input; dust inputs at 30 bps quote 0; a 1/1 deposit into a non-empty
  pool mints 0 shares but is absorbed in full; a shares=0 pool with reserves
  treats 100/100 as a first deposit.
- **Swap**: quotes can exceed input (100 → 5000 on a skewed pool);
  token-mismatched paths quote happily — path continuity is never checked.
- **Wire shims**: QUIC varint roundtrip fails at `v = 2^62` (tag-bit
  collision; no cap check in the source); `putVar2` corrupts `v = 16384`
  (reads back 0); `decodePn`'s ±½-window property is conditional
  (counterexample `largest=9, w=256, trunc=200` → returns 200); the shortvec
  writer emits 4 bytes for `128^3` (not compact-u16); and **no shortvec
  decoder exists anywhere in `prog/solana/`**, so L13's decoder half has no
  source referent at all.

### OPEN — 16 entries, each with a stated reason

Incl.: Swap exact-out roundtrip/minimality in general (the monotonicity
blocker is now removed; what remains is the `findHi`/`searchMinIn`
fuel-and-invariant argument — 128 bisection steps over a possible 2^128 range
is exact-margin, not slack); general `closePos`/`openPos` bookkeeping
(Except do-notation match-under-binder defeats core-Lean tactics; concrete
fixture instances were proved instead); Airdrop SHA-256 FIPS equivalence
(cryptographic assumption, = spec L1); X402 general base64 roundtrip.

### Disclosed exception

One theorem (X402 E-8, a `jsonEscape` string identity) is proved with
`native_decide`, because `String.foldl` is not kernel-reducible in Lean 4.36
so `decide` cannot evaluate it at all. That adds the standard
`Lean.ofReduceBool` axiom to that single theorem's trust base. It is **not** a
`sorry` (the tree-wide grep is empty — §6), but it is a weaker guarantee than
a pure kernel proof, and it is disclosed in the proof file header and the
invariant ledger rather than hidden.

## 6. Final verification (all re-run by the coordinator on the final tree)

- **`lake build`: OK** — 26 jobs, completed successfully.
- **Existing suite: ALL 13 PASS.** `./bench.sh` (BENCH_REPS=1, suites on), exit 0,
  wall 356 s, raw output `evidence/bench-2026-11-29-205936.txt`:
  run_effects · run_closures · run_arrays · run_sha · run_ed25519 · run_p2_crypto ·
  run_quic · run_gossip · run_simd · run_vote · run_tower · run_init · run_switch
  — every one PASS. (run_quic_interop.sh is not part of bench.sh's loop; it needs
  live aioquic/quinn peers and UDP, unavailable in this sandbox — unchanged from
  master, where it is likewise run manually.)
- **New property suite: PASS.** `bash tests/props/run_props.sh` → exit 0, 20 PASS
  lines, `total_bad=0`.
- **Proofs: all kernel-check.** `lake env lean proofs/<file>.lean` → exit 0 for
  all six files (re-run individually by the coordinator).
- **`sorry` count: 0.** `grep -rn "sorry\|admit"` over `proofs/`, `tests/props/`,
  `Lsc/`, `Poc/`, `prog/`, `rt/`, `Main.lean` → no matches. (The one
  `native_decide` exception is disclosed in §5; it is not a sorry and adds only
  the standard `Lean.ofReduceBool` axiom to one theorem.)
- **Git status of the branch:** 4 commits on top of master, nothing pushed:
  - `bc8ea36` slim: drop regenerated expected-vector fixtures (1,623 LOC)
  - `498346f` speed: disable linters in lsc's runFrontend options
  - `1c24ce6` props: property/regression tests for 13 historical bugs (23 mined)
  - `6e16800` proofs: invariant ledger — 81 theorems proved, 26 counterexamples, 16 open
  - plus this report. Working tree otherwise clean except pre-existing untracked
    files that were already on master (LEAN-SVM-EVAL.md, PERPS-DATA-REPORT.md,
    LEAN-PAGE-CONNECT-REPORT.md, SUBMS-PRECONFIRM.md, fly.toml,
    evidence/bench-2026-11-29*.txt) — none of them created by the deletion pass,
    none of them pushed anywhere.
- **Public repo check:** `Solizardking/solana-lean` untouched — no pushes, no
  PRs, no edits. The branch `slim-prove-speed` exists only locally.

## 7. Honest gaps

1. **50% deletion not reached** (9.3%): blocked by generated-but-load-bearing
   code (5,157 LOC), a fully-reachable hand-written tree (no dead code found),
   the evidence trail, and the live perps page's byte contract. §2 has the math.
2. **100× speed not reached** (≈×1.09 on one compile path, nothing elsewhere):
   the bottleneck is Lean-frontend elaboration of `prog/` sources, outside the
   permitted edit scope; runtime gaps are codegen research problems. §3.
3. **Source-level proofs for `prog/` wire codecs (L9/L10/L13) remain OPEN**:
   workspace-memory style needs a memory model first (the Aristotle spec's own
   scoping question). Shim-level results + counterexamples landed instead. §5.
4. **5 of 23 fixed bugs are untestable** in this environment, each with a
   concrete reason recorded in `tests/props/BUG-LEDGER.md`. §4.
5. **15 spec properties (L1–L8, L11, L12, L14, L15) were not attempted** beyond
   the L9/L10/L13 wire work: they need the same workspace memory model (SHA-2,
   ed25519, X25519/HKDF/AES-GCM, TLS key schedule, tx no-silent-substitution,
   gossip parse∘build). The prep package already scopes them; nothing about
   this pass changes their status.
6. The counterexamples in §5 are **findings about the PoC/stub code as written**
   (the X402 verifier is a documented stub; Perps `setPrice` is a demo feed
   setter). They are recorded so the invariants are now explicit and tested
   against reality — fixing the PoCs was outside this pass's orders.
