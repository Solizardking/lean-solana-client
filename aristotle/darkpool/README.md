# Aristotle / Harmonic prep — Dark Pool package (PREP ONLY)

Status: **prepared, not submitted.** No Aristotle submission has
been made, no Harmonic account action taken, no credits spent.
This package extends the 2026-11-27 L-series prep (`../README.md`,
`../lean-client_spec.md`) with the Dark Pool PoC's properties
(`darkpool_spec.md`, D1–D10).

## Contents

- `darkpool_spec.md` — the D-series properties, each grounded in
  the real Lean functions of `Poc/DarkPool.lean`, with
  proved-here / trial / assumption / open status.
- `DarkPoolAristotle.lean` — a self-contained Lean 4 file for
  Aristotle's proof API: the complete Dark Pool model (the real
  SHA-256 from `Poc/Airdrop.lean` included verbatim; all model
  definitions copied mechanically from `Poc/DarkPool.lean` and
  re-verified by elaboration) with the seven hardest theorems
  stated with `sorry`:
  T1 `preimage_inj` · T2 `verifyFill_facts` ·
  T3 `settle_conservation` · T4 `matchList_fills_bounded` ·
  T5 `matchList_no_skip` · T6 `sortCands_sorted` ·
  T7 `submitOrder_conservation`.
  In the shipped module all seven are **already proved with zero
  `sorry`** — the trial measures re-derivation difficulty, the
  established shape for a first proof-API submission. The file is
  not part of the client build and is never imported by it.

## The two routes

1. **Aristotle proof API (open now).** Accepts individual Lean 4
   files with `sorry` placeholders and runs proof search.
   `DarkPoolAristotle.lean` is ready to upload as-is. Toolchain
   pin: Lean v4.36.0 (the client's).
2. **Harmonic codebase-verification track (not yet for Lean).**
   Per Harmonic's published scope, the codebase track accepts
   C/Rust/Verilog today; Lean support is announced as returning.
   This package is Harmonic-ready when it lands: the spec (D1–D10)
   is written against the real codebase, and the model is a
   single self-contained module with no build-system deps beyond
   the toolchain.

## What a first trial submission would contain

Exactly one file: `DarkPoolAristotle.lean` (490 lines, 7 sorries),
plus the D-series spec as the cover note. Expected outcome classes
per target, honestly assessed from the shipped proofs' difficulty:
T1/T2 are decomposition-and-reasoning proofs (short in the shipped
module); T4/T5 are list inductions with an invariant to discover;
T6 is a selection-sort sortedness proof; T3/T7 are the long ones —
T3's shipped proof composes ~30 accounting lemmas about assoc-list
ledgers and escrow sums, and is the realistic stretch target.

## Open scope questions

- **Hash function in the trial file.** The file carries the real
  SHA-256 (verbatim from `Poc/Airdrop.lean`) rather than an opaque
  stub, so `commitOf` is the genuine function. None of T1–T7 needs
  to unfold it (T1 is about the pre-hash encoding). If Aristotle's
  environment charges for definition size, an opaque-`sha256`
  variant is a mechanical fallback.
- **`partial def` style — does not apply here.** The L-series
  prep's lead scope question was the client's workspace-memory
  `partial def`s. The Dark Pool model is pure structural functions
  and structural recursion only (the one recursive matcher,
  `matchList`, is structural on the candidate list; the sort runs
  on an explicit fuel equal to the list length), so this package
  raises no partiality question.
- **Multi-file vs single-file.** The shipped development splits
  end-to-end corollaries into `proofs/DarkPoolInvariants.lean`;
  the trial file is deliberately single-file per the proof API's
  shape. If a codebase-track submission opens for Lean, the
  two-file shipped form is the honest artifact.
- **Credits / allocation.** Unchanged from the L-series prep: any
  spend is the dev's call, against the existing Harmonic grant
  accounting recorded there. This package spends nothing.

## Verification of this package

- `lake env lean aristotle/darkpool/DarkPoolAristotle.lean`
  elaborates with exactly 7 `sorry` warnings (the targets) and no
  errors (checked 2026-11-29).
- The definitions were extracted mechanically from
  `Poc/DarkPool.lean` / `Poc/Airdrop.lean` (declaration-level
  diff: all model definitions present, only demo drivers and
  theorems omitted).
