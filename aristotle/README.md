# lean-solana-client × Harmonic Aristotle — run record

**Status: PREP COMPLETE — SUBMISSION BLOCKED on vendor language support.**
Opened 2026-11-27 on the dev's order ("get our lean client ready for
formal verification with harmonic"). Nothing uploaded, nothing submitted,
zero credits spent. Spec: `lean-client_spec.md` beside this file.

## Why blocked

Aristotle verifies C, Rust, and Verilog only. Per Harmonic's FAQ
(aristotle.harmonic.fun/docs/faq, checked 2026-11-27): a project with
only Lean files "does not perform any verification and returns an
unsupported-language notice"; "Lean support will return in the coming
months." The client is ~12,841 LOC of pure Lean (70 files, master
109ea1c) with no Rust/Cargo surface; its only C is benchmark baselines
and Lean-generated build output — neither is a submittable artifact.
Submitting today would burn grant credits for the notice.

## Survey facts (2026-11-27)

- Components: `Lsc/` (own Lean⇒x86-64 compiler — excluded from scope),
  `prog/crypto/` (sha2 + SHA-NI + x8, ed25519 scalar+IFMA, x25519,
  aesgcm, hkdf), `prog/quic/` (QUIC + TLS 1.3, RFC 9001 vectors
  byte-exact), `prog/solana/tx.lean` (TPU transfer builder),
  `prog/gossip/` (CRDS wire), `rt/`, `demo/`.
- **Zero `theorem` statements exist anywhere in the repo** — the earlier
  "proofs" were test/evidence runs. The spec in this folder is the first
  formal statement set; that gap is now closed on paper.
- Implementation style is workspace-memory procedures (`partial def`
  over a raw `w : UInt64` pointer) — any prover route needs a workspace
  memory model or pure shims. Recorded in the spec as the lead scope
  question for Harmonic.
- The repo is public, so the disclosure weight of a future upload is
  lower than the Dark Protocol pilot's — the per-project approval gate
  still applies in full.

## Environment blockers (independent of the language blocker)

- **Aristotle CLI not installed.** The pilot venv died with the
  2026-11-24 VM replacement. Restore per harmonic-grant READINESS §0.1:
  `python3 -m venv ~/workspace/aristotle-cli/venv` + pip install
  aristotlelib==3.4.0. Attempted twice 2026-11-27 — both died mid-install
  on home-volume **EDQUOT** (httpcore, then pydantic_core); partial
  venvs removed. Retry when quota relief lands.
- **Balance unverified** for the same reason (needs the CLI). Expected:
  the redeemed $5,000 grant, exactly 5,000 at last record. Login state
  (credentials file) to be confirmed at restore; never print it.
- Because the CLI is down, `aristotle submit --dry-run` could not be
  run; the bundle plan in the spec is written but unverified against
  the CLI.

## Decisions owed by the dev

1. **Route.** (a) Prep-only now; submit when Aristotle Lean support
   returns (spec is ready; zero spend). (b) A local Lean-kernel proof
   track in-repo for the roundtrip properties (L5/L9/L10/L13) — real
   proofs, no Harmonic credits, also the strongest possible state to
   hand Aristotle later. (c) Commission a Rust or C port of one slice
   purely as an Aristotle target — changes the artifact; not
   recommended as a first move. (a)+(b) is the preparer's
   recommendation.
2. **Allocation.** The client is in neither BUDGET-5000 nor the
   READINESS queue (Dark 7 is Q1). A future run needs its own line —
   the only uncommitted funds are the 600-credit reserve, earmarked
   for the existing rows.
3. **Scope question to Harmonic** (when a channel opens — none is on
   record): how their Lean mode will treat `partial def` workspace
   code, and the Lean toolchain version they target (client pins its
   own toolchain file).

## Next actions when unblocked

- Lean support announced → restore CLI → `aristotle balance` →
  secret-scan the staged bundle → `--dry-run` line must match the
  staged list → dev's per-project approval → submit ONE property group
  with the dev's hard cap → record project/task IDs here → monitor per
  the harmonic-aristotle skill (questions surfaced verbatim, never
  answered for the dev; verdicts recorded exactly; refutations are
  findings, never spec-weakened away).
