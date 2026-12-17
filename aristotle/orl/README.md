# Aristotle / Harmonic prep — ORL package

Status: **B2 SUBMITTED 2026-12-05** (dev's explicit one-word go,
"Submit", 10:31 EST — the per-project disclosure approval for
this project). Aristotle project
`c960d295-0d1e-4cc4-bc95-00e5ec4f4289` (`solana-ai-inference-orl`):
the 5-file bundle below was uploaded exactly once and the project
was created; see "B2 submission" at the end of this file for the
full record. **B1 (the Lean proof-API track) remains PREPARED,
NOT SUBMITTED** — the dev's go covered the prepared B2 bundle.
No question has been answered; no credits were purchased; no
`continue` has been run.

This package is the Harmonic/Aristotle companion to the Lean PoC
`Poc/Orl.lean` (the "Brave New World" essay — Consensus Learning,
on-chain reinforcement learning, and the `solana_ai_inference`
validator network), prepared 2026-12-05 in the shape of the Dark
Pool package (`aristotle/darkpool/`).

## Contents

- `OrlAristotle.lean` — **B1, the primary track.** A self-contained
  Lean 4 file for Aristotle's proof API: the complete ORL model
  (the real SHA-256 from `Poc/Airdrop.lean` included verbatim; all
  model definitions copied mechanically from `Poc/Orl.lean` and
  re-verified by elaboration) with the six hardest theorems stated
  with `sorry`:
  T1 `kept_sound` · T2 `weightedSum_le_of_all_le` ·
  T3 `weightedSum_ge_of_all_ge` · T4 `totalReward_append_single` ·
  T5 `rateData_attribution` · T6 `totalAttribution_append_single`.
  In the shipped module all six are **already proved with zero
  `sorry`** — the trial measures re-derivation difficulty, the
  established shape for a first proof-API submission. The file is
  not part of the client build and is never imported by it.
  347 lines, 15,387 bytes,
  sha256 `7e6007c2f22383725876febafaddca9d17356b3361bcda98f964d44a33e599e2`.
- `orl_spec.md` — the O-series properties (O1–O12), each grounded
  in the real Lean functions of `Poc/Orl.lean`, with
  proved-here / trial / assumption / open status.
- `rust-registry_spec.md` — **B2, the secondary track.** The
  R-series properties for the Rust codebase track. Originally
  stated against the program's IDL; **restated from the real
  source on 2026-12-05** (see "B2 completed" below) — the code
  differs from the IDL on the program id, the instruction names,
  the error codes, and the complete absence of the essay's
  reward-attribution rule. The spec file is the authoritative
  record of every discrepancy.
- `bundle-solana-ai-inference/` — **the staged B2 bundle**
  (hand-built, 5 files, dry-run verified — details below).

## Verification of this package

- `lake env lean aristotle/orl/OrlAristotle.lean` elaborates with
  exactly 6 `sorry` warnings (the targets) and no errors
  (checked 2026-12-05).
- The definitions were extracted mechanically from
  `Poc/Orl.lean` / `Poc/Airdrop.lean` (declaration-level copy;
  non-target theorems omitted, target theorems restated with
  `sorry` at the end of the file).
- The shipped module itself: `lake build` green, `poc-orl` binary
  22/22 checks, zero `sorry` under `Poc/Orl.lean` (the only
  occurrence of the word is in its header doc, stating that).

## Secret scan (per the Aristotle skill, run 2026-12-05)

- Filenames in this package (`OrlAristotle.lean`, `orl_spec.md`,
  `rust-registry_spec.md`, this README): **no hits** for keypair,
  secret, .env, id_rsa, .pem, deploy, mnemonic.
- Contents: **no hits** for PEM blocks, `PRIVATE KEY` markers,
  mnemonic / seed-phrase text, or `api_key` assignments. One benign
  hit: the word "keypair" in `rust-registry_spec.md`'s bundle plan,
  in a sentence about *excluding* keypair fixtures from any future
  bundle. No keypair material exists in this package.

## CLI / balance / dry-run record

- CLI present: `~/workspace/aristotle-cli/bin/aristotle`,
  `aristotlelib 3.4.0` (the pinned version).
- `aristotle balance` was attempted read-only on 2026-12-05 with
  sanitised `NO_PROXY=localhost,127.0.0.1` env: it **timed out**
  (ConnectTimeout on `GET /billing/balance`, retried, no answer) —
  the recurring whole-VM egress stall, not a credential rejection.
  Balance is therefore **unknown at prep time**; re-check before any
  approved submission.
- **Balance retry 2026-12-05 ~10:15 EST (dev-approved follow-up):
  SUCCEEDED.** Exact lines returned (observed at
  2026-12-05T15:15:46Z): `Available balance: 805 Credits` ·
  `Free: 0 Credits` · `Purchased: 805 Credits` ·
  `Granted (active grants): 5,500 Credits` ·
  `Credit unit: 1 Credit = 10,000 small credits` ·
  `Next expiry: 2027-11-25T22:00:00+00:00`. (Available appears to be
  the spendable purchased line; the granted line is reported
  separately by the CLI — no interpretation beyond the CLI's own
  lines is claimed.)
- **No `aristotle submit --dry-run` was run for B1.** Precedent: the
  darkpool package (the house shape for the Lean proof-API track)
  prepared its trial file by local elaboration only and ran no
  dry-run; a dry-run is a submit-shaped command and belongs to the
  approved-submission step, not prep. **For B2 a dry-run HAS now
  been run** against the staged bundle (dev-approved follow-up,
  2026-12-05) — see "B2 completed" below.

## B2 completed (2026-12-05, dev's explicit approval to clone and process solana-clawd)

**Clone.** `Solizardking/solana-clawd` cloned to
`~/workspace/solana-clawd` via SSH-over-443 (`ssh.github.com:443`,
socat PROXY from `$https_proxy`, key `~/.ssh/id_ed25519`), with
`core.hooksPath=/dev/null`, no submodules, and read-only
inspection only — nothing in the clone was built, run, or
modified. Evidence: `ls-remote` HEAD and clone `git log -1` agree:
`2fe500368fe1bf1f36c3c5c145be891545eb2760` (2026-11-29,
"chore: refresh commit leaderboard [skip ci]"); 17,168 files
checked out.

**Source located.** The `solana_ai_inference` program is a single
file: `programs/programs/solana-ai-inference/src/lib.rs`
(1,548 lines) in the workspace at `programs/programs/`
(crate `solana-ai-inference 0.1.0`, `anchor-lang 0.30.1`,
`solana-program 1.18.20`). Key locations: `submit_data` line 270,
`rate_data` line 309, `register_validator` line 715,
`initialize_model` line 172. `declare_id!` (line 4) is
`Bg96xPuC3Mt2xnEnQPQBJY8QBqD6J7hn3WgnqDK43pKT` — **not** the
IDL/essay address.

**Spec restated from code.** `rust-registry_spec.md` was rewritten
against the source. Headline discrepancies (full list of 11 in the
spec; code wins on every one):

- There is **no `become_validator`** (it is `register_validator`),
  **no `claim_stake_rewards`**, and **no attribution arithmetic
  anywhere**: `rate_data(quality_score: u8)` takes no
  `term_reward`, `DataSubmission` has no `term_reward` field, and
  `ModelRegistry` has no `term_reward_rate`. The essay's
  `quality_score × term_reward_rate` rule is not implemented;
  R3 now states what `rate_data` actually writes.
- Error codes are the code's 26 variants (6000–6025), not the
  IDL's five: e.g. `InvalidQualityScore` is 6006 (not 6000),
  `InsufficientStake` is 6014 (not 6004), and there is no
  `NoRewardsAvailable`.
- `ModelRegistry.validation_count` is never incremented by any
  instruction (R7 corrected); validator baseline reputation is
  100, not 0 (R1 corrected); `REWARD_BASE_RATE_BPS` is a dead
  constant (R8 corrected).

**Bundle staged.** `bundle-solana-ai-inference/` — explicit
hand-built list, 5 files, 130,958 bytes raw total:

| File | Bytes | sha256 |
| --- | --- | --- |
| `Cargo.lock` | 67,526 | `cdb4544af0d85158b21d1d40020ba5b27ba128a9008b14f6ada95dad79b1c5fe` |
| `Cargo.toml` (crate) | 485 | `ec974775e68e3bbe47d1288ceda393668231e20d3829489e197e30baeba867b0` |
| `solana_ai_inference_spec.md` | 13,789 | `9673beea82493770e547dc2e3901e58a16309183cfa9909590810272d414db16` |
| `src/lib.rs` | 48,933 | `b82385183686c3271caaa911c795784a6d07c0741b3dacd1b886d590bdd0260b` |
| `workspace-Cargo.toml` | 225 | `7a9558f7cf4ec20f89aa39e4fe2ca6b1c50ab16d068bf30e44d2e7d39c582fcd` |

Bundle hash (sha256 of the five files concatenated in sorted
path order): `3cf726fb13405a11aa3df52ad7712ea38a0948276f060bf835cfaf13803added`.
Excluded by construction: `target/`, `.git/`, `node_modules/`,
the TypeScript client, tests, deploy scripts, all other crates.

**Secret scan (staged list, 2026-12-05).** Filenames: **no hits**
for keypair, secret, .env, id_rsa, .pem, deploy, mnemonic.
Contents: **no hits** for PEM blocks, `PRIVATE KEY` markers,
mnemonic / seed-phrase text, or `api_key` assignments. One benign
hit: the word "secret" inside the phrase "secret-scan" in the
spec's own bundle section. No keypair material is in the bundle.

**Dry run (2026-12-05).** `aristotle submit --dry-run` (CLI
3.4.0, sanitised `NO_PROXY=localhost,127.0.0.1`, project name
`solana-ai-inference-orl`, prompt pointing at R1–R9 in the bundled
spec) returned, verbatim:

```
The folder's 5 files that go up:
  Cargo.lock
  Cargo.toml
  solana_ai_inference_spec.md
  src/lib.rs
  workspace-Cargo.toml
Dry run: would upload 5 files (29.5 KB).
```

The 5 file names match the staged list **exactly**. The CLI's
29.5 KB is its compressed upload size; the staged raw total is
130,958 bytes — the count and identity of files, which is what
the dry run exists to verify, match. Nothing was uploaded; no
credits were spent.

**Balance (already known).** 805 purchased + 5,500 granted
credits, checked 2026-12-05T15:15:46Z.

**Status remains PREPARED, NOT SUBMITTED.** A real submission of
either track needs the dev's separate explicit go.

## B2 blocker history (resolved 2026-12-05 — kept for the record)

The Anchor Rust source of `solana_ai_inference` is not in either
local solana-clawd checkout (`~/workspace/solana-clawd-ai-training`,
`~/workspace/prover-model-build/solana-clawd-ai-training`) — only its
IDL is. The Rust programs present locally are other surfaces
(`clawd-core`, the `clawd-registry`/`clawd-treasury` stubs, and
OnChain-Ai's `model-registry`), none implementing
`become_validator` / `rate_data` / `submit_data`. A fresh HTTPS clone
of `github.com/Solizardking/solana-clawd` attempted 2026-12-05
timed out after 60 s (egress stall) and landed nothing. Staging a
bundle from the wrong program would be a false artifact, so B2
stops at the spec + bundle plan in `rust-registry_spec.md`. One R3
caveat is recorded there: the exact attribution arithmetic must be
re-stated from the source's code (not the essay) before submission.

**Clone retry 2026-12-05 ~10:16 EST (dev-approved follow-up):**
HTTPS clone of `github.com/Solizardking/solana-clawd` was retried
with a 120 s timeout — it stalled in `Cloning into…` and landed
nothing (no directory remains). The tool result then failed an
execution-risk check, which prohibits processing cloned content
(git operations inside it, copying/staging its files, building it)
without the dev's plain-words go-ahead on that specific risk. The
SSH-over-443 fallback clone was therefore NOT attempted in this
pass. B2 remains blocked on: (1) a clone that completes, and
(2) the dev's go-ahead to process the cloned tree once it lands.

## Claim ceiling

Prep only. If a trial is ever submitted and completes, its outcomes
may be published per-property exactly as returned, with the ceiling
"formally verified under stated assumptions" — and for B1 the
honest framing that the shipped Lean module already proves all six
targets, so the trial measures Aristotle's re-derivation, not the
model's correctness. No verdict of any kind exists yet.

## The exact next step (dev's call)

For B1, on the dev's explicit approval of this project: re-check
`aristotle balance`, then submit the single file
`OrlAristotle.lean` (15,387 bytes) with `orl_spec.md` as the cover
note via the Aristotle proof API. For B2: the source has landed,
the spec has been restated from code, and the bundle is staged,
scanned, and dry-run-verified (see "B2 completed" above) — the
only remaining step is the dev's separate submission approval,
then `aristotle submit` on `bundle-solana-ai-inference/` exactly
as dry-run. **That approval was given and the submission made —
see "B2 submission" below.**

## B2 submission (2026-12-05, dev's explicit go: "Submit", 10:31 EST)

- **Pre-submit bundle re-verification (same day):** file list
  unchanged (the same 5 files), per-file sha256 all match the
  table above, raw total 130,958 bytes, bundle hash recomputed
  and matching exactly:
  `3cf726fb13405a11aa3df52ad7712ea38a0948276f060bf835cfaf13803added`.
  The bundle submitted is byte-identical to the dry-run-verified
  bundle.
- **Balance before:** the submission-day re-check attempted
  immediately before submitting timed out (ConnectTimeout on
  `GET /billing/balance` after 4 attempts over 110 s — the
  whole-VM egress stall, not a credential rejection). The last
  successful balance read stands as balance-before: **805
  purchased + 5,500 granted credits, 2026-12-05T15:15:46Z**
  (recorded above). A post-submit balance read at
  2026-12-05T15:49Z timed out the same way, so **balance-after is
  not yet known**; no interpretation is claimed.
- **Submission — exactly once.** `aristotle submit --json
  --project-dir bundle-solana-ai-inference --name
  solana-ai-inference-orl` with the prompt directing Aristotle to
  verify properties R1–R9 in the bundled
  `solana_ai_inference_spec.md` (spec restated from code:
  program id `Bg96xPuC3Mt2xnEnQPQBJY8QBqD6J7hn3WgnqDK43pKT`,
  `rate_data` quality-score only, 26 error variants 6000–6025).
  Questions left enabled (no `--no-questions`); no `--wait`.
  The CLI printed, verbatim in substance: `Uploading 5 files.`
  → (after ConnectTimeout retries on `POST /project`) →
  **`Project created: c960d295-0d1e-4cc4-bc95-00e5ec4f4289`** →
  `Open in Aristotle Web:
  https://aristotle.harmonic.fun/projects/c960d295-0d1e-4cc4-bc95-00e5ec4f4289`
  → `Project name: solana-ai-inference-orl`. The submission
  therefore **landed**; no second submission was made or will be
  made under this approval.
- **Project ID:** `c960d295-0d1e-4cc4-bc95-00e5ec4f4289`.
- **Task/run ID:** not yet retrievable. The submit CLI's own
  follow-up `GET …/tasks` failed with ConnectTimeout after 4
  attempts over 111 s, and the local 280 s timeout then killed
  the CLI while it was polling declarations (`SUBMIT_EXIT=124`
  is the local timeout, not an Aristotle verdict). Subsequent
  polls — `aristotle show --json` (×2), `aristotle tasks`,
  `aristotle questions`, `aristotle balance`, and a final
  `aristotle tasks` retry — all timed out identically
  (ConnectTimeout, 4 attempts, ~110 s each) through
  2026-12-05T15:54Z. This is the recurring egress stall; the
  `POST /project` got through during a break in it.
- **Property counts / status:** not yet retrievable (same
  stall). Nothing is claimed about proved/refuted/in-progress
  counts.
- **Clarifying questions:** none observed — but the questions
  endpoint also timed out, so a question may exist unobserved.
  None has been answered. First successful poll must check
  `aristotle questions c960d295-0d1e-4cc4-bc95-00e5ec4f4289` and
  surface any question verbatim to the dev.
- **Monitoring state left:** project created and (by the CLI's
  creation semantics) its task queued/running server-side;
  local monitoring is blocked only by the egress stall. Next
  step when egress clears: `aristotle show --json
  c960d295-0d1e-4cc4-bc95-00e5ec4f4289`, `aristotle questions
  c960d295-0d1e-4cc4-bc95-00e5ec4f4289`, `aristotle balance`,
  and record task ID, property counts, and balance-after here.
  **Do NOT re-submit and do NOT run `aristotle continue`
  unasked.**
