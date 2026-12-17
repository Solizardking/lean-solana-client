# JIT integration report — lean-svm-jit → solana-lean Phase 3

Date: 2026-11-29 (~16:42–17:05 EST). Work done locally in
`~/workspace/solana-lean-clone/` (branch `main`, on top of `7a4484b`).
**Nothing pushed.** Reference clones kept at `~/workspace/lean-svm-jit-ref/`
(`jit/`, `svm/`).

## What lean-svm-jit actually is at e87de67e (grounded read)

`aeyakovenko/lean-svm-jit` @ `e87de67ea11e88ba068924e11eb03000abfa1251` —
created 2026-11-29 ~18:21 UTC, 7 commits all that day, single author
(Anatoly Yakovenko), latest 21:31 UTC. It is a **sBPF v0..v3 → x86-64 JIT
compiler written and verified in Lean 4**, plus two execution artifacts:

- **Lean side (8,241 lines):** sBPF ISA/ELF loader/static verifier
  (`Sbpf.lean`), executable operational semantics with 4-region memory,
  64-deep frames, CU metering (`SbpfSem.lean`), a canonical 77-instruction
  x86-64 subset with encoder/decoder (`X64.lean`), the JIT in eager +
  block-chaining lazy modes (`Jit.lean`), a pure-Lean `-fPIC` ELF64
  emitter (`ElfX64.lean`), and a self-compile unit (`SelfCompile.lean`)
  that emits the JIT + loader + verifier + W^X executor + LiteSVM C ABI
  as a standalone shared library. **70 theorems** (X64Proofs 12,
  SafetyProofs 17, BountyProofs 25, BoundaryProofs 14, ElfX64 3):
  encoder roundtrip, `#UD/#DE/#GP/#SS`-freedom, CU termination,
  ALU/branch refinement, IX/CPI boundary rules, constant memory per tx.
- **Rust side (~10,400 lines incl. tests):** a zero-dependency engine
  (`--no-default-features` → 0 external crates) with a drop-in LiteSVM
  API behind the default feature; differential fuzzing vs `litesvm
  0.18.2` and Agave benchmarks are CI-produced (upstream, not re-run here).
- **Facts re-verified against the current tree** (not just the old eval):
  toolchain `leanprover/lean4:v4.36.0` (same as solana-lean + lean-svm),
  `lake-manifest.json` packages `[]` (zero Lean deps), lean-svm still at
  `0b534f9d` with full Apache-2.0 text.
- **License caveat (new, load-bearing):** lean-svm-jit has **no LICENSE
  file**. Its Rust crate's `Cargo.toml` declares `license = "Apache-2.0"`,
  but the repo/Lean sources carry no license text. → reference-only
  treatment; nothing vendored.
- **Axiom nuance (measured):** no `sorry`, no declared axioms, no
  `sorryAx` (upstream CI checks exactly that). Spot-checked
  `#print axioms`: `jit_bounty_bridge`,
  `ix_deserialize_lamport_conservation`, `sbpf_terminates_within_cu` rest
  only on the 3 standard axioms; the encoder chain
  (`x64_decode_encode_roundtrip`, `jit_assembled_no_ud`) additionally
  rests on 5 `bv_decide` native-reflection axioms from byte-encoding
  helper lemmas — small, standard, mechanically removable, and now
  recorded in our eval instead of glossed over.

**Reproduced on this VM:** `lake build` exit 0 with all proofs;
self-compiled `libleansvm_jit.so` at **25,272 bytes**, `ldd` →
statically linked, direct run → `self-test PASS (r0=55, …)` — every
figure identical to upstream's README. lean-svm compiled
`Examples.Counter` to **1,256 bytes / 115 instructions**, matching
upstream's documented size.

## What was integrated, and where (solana-lean clone)

- `docs/JIT-EVAL.md` — the honest evaluation above, in the repo's
  measured/upstream labelling style.
- `docs/JIT.md` — Phase 3 track page: what upstream built (credited +
  linked), our contribution lane (semantics agreement, differential
  oracle over JIT output, verified programs through the JIT), build/run
  instructions, license/attribution section.
- `ROADMAP.md` — Phase 3 expanded from 2 lines into the concrete track
  (pin + conformance, differential oracle, semantics agreement, verified
  programs through the JIT), explicitly building on toly's repo as the
  reference implementation line.
- `README.md` — related-work bullet for lean-svm-jit now points at
  `docs/JIT.md` (one-line change).
- `jit/PINNED.md` + `jit/fetch.sh` — **pinned reference** (chosen over a
  submodule and over a Lake dependency: keeps the verified core
  dependency-free, keeps pin bumps deliberate, and avoids vendoring
  while upstream's license text is missing; rationale written in
  PINNED.md). Pins: lean-svm `0b534f9d…`, lean-svm-jit `e87de67e…`.
  `fetch.sh` is idempotent and verifies HEAD == pin (ran green here).
- `jit/difftest/` — the differential harness (below) + recorded results.
- `jit/collaboration-draft.md` — draft issue text for
  aeyakovenko/lean-svm-jit offering the harness results back, noting the
  missing LICENSE and the `serialize_parameters` layout coupling.
  **Draft only — nothing posted.**
- `docs/CONTRIBUTION-LOG.md` — entry appended per the repo's
  no-entry-no-merge rule (area `jit`, upstream credited in the entry).
- `CONTRIBUTORS.md` — the dev's row gains the `jit` area; a separate
  credited-upstream note names Anatoly Yakovenko as author of the
  referenced work — explicitly *not* a contributor row, since nothing of
  his was vendored or merged.
- `.gitignore` — `jit/.deps/` and harness build artifacts.

## Harness result — real run, AGREE

`jit/difftest/run.sh` (exit 0, verdict **AGREE**; full output in
`jit/difftest/RESULTS.md`):

- Program: upstream `Examples.Counter`, compiled by pinned lean-svm
  (1,256 B, v3, 115 slots, 45 blocks). Scenario: counter account = 41,
  instruction Increment. The Lean side serializes the account input
  byte-for-byte as the Rust engine's `serialize_parameters` does.
- **Semantics** (`SbpfSem.runFuel`, Lean): `sem_exit=0 sem_r0=0
  sem_counter=42`.
- **Native JIT** (Rust zero-dep engine, Eager mode, executing the
  emitted x86-64): `jit_result=ok jit_counter=42`.
- **Compile digest**: 11,147 bytes emitted, FNV-1a `5a4fa06bfe8c1070` —
  identical across upstream's conformance oracle, our Lean harness, and
  the Rust JIT (upstream's Lean↔Rust conformance claim, reproduced).
- Honest scope, stated in the harness README + RESULTS: the semantics
  are upstream's own `SbpfSem` (the JIT's source semantics), so v1 is a
  proved-refinement-vs-execution + cross-language conformance check, not
  yet an independent-implementation differential. When solana-lean's
  Phase 0 semantics land, they become the reference.
- Rust harness build locked exactly **2 packages** (engine + harness) —
  zero external crates, as designed.
- No blockers were hit; the only fixes needed were harness-side
  (Lean 4.36 `Array.replicate` naming, exhaustive match arm, avoiding
  upstream Conformance's root `main` by importing modules directly).

## Verification of the clone itself

- Pre-existing content check as before: `examples/credit/Credit.lean`
  typechecks against the pinned lean-svm (`lake env lean`, exit 0; two
  pre-existing unused-simp-arg linter warnings in that file, untouched).
- All new docs cross-checked for internal consistency (pins, shas,
  license facts, relative links).
- `git status` clean after committing.

## Local commits (not pushed)

```
c5a0354 docs: contribution log + contributors for the JIT track integration
31a1a68 jit: pinned upstream references + differential harness (Counter: AGREE)
5db313a docs: Phase 3 JIT track — evaluate + document aeyakovenko/lean-svm-jit @ e87de67e
```
on top of `7a4484b` (current public main).

## Left for the dev

Push when ready (the clone's origin is already the ssh.github.com:443
transport):

```bash
cd ~/workspace/solana-lean-clone && git push origin main
```

(3 commits: `5db313a`, `31a1a68`, `c5a0354`.) After pushing, the
contribution-log link (`…/tree/main/jit`) resolves. The collaboration
draft (`jit/collaboration-draft.md`) is ready to adapt/post as an issue
on aeyakovenko/lean-svm-jit whenever — it is not posted.
