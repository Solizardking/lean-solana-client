# Crust Client V0 / batch correspondence receipt

Exact source baseline: PR #45 head `5d3054ff84ebf8308fac119904db0b8a641b92ff`. The existing independent Nat model and compiler-generated checked-u64 model were both built on Linux with Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with warnings as errors. Each module separately passed leanchecker. New `BatchCorrespondence.lean` imports both and proves that all three generated functions return the matching independent Nat result for all bounded u64 inputs (explicit hypotheses).

- remaining_correspondence: propext, Quot.sound
- complete_correspondence: propext
- count_correspondence: propext, Quot.sound

No sorryAx or other additional axioms reported. New module built with warnings as errors and passed leanchecker exit 0. These are fictional pure counting functions. This is not a theorem about compiled native bytes, actual ledger/validator execution or network consensus. The historical native CLI receipt is unchanged; it was not rerun in this review. Source-generation equality was previously checked; no fresh generator run here.

From a clean local directory with the three Lean files and the pinned toolchain on PATH:

```
lean -DwarningAsError=true -o BatchSummary.olean BatchSummary.lean
lean -DwarningAsError=true -o GeneratedBatchSummary.olean GeneratedBatchSummary.lean
LEAN_PATH=. lean -DwarningAsError=true -o BatchCorrespondence.olean BatchCorrespondence.lean
LEAN_PATH=. leanchecker BatchSummary
LEAN_PATH=. leanchecker GeneratedBatchSummary
LEAN_PATH=. leanchecker BatchCorrespondence
```

Next: independent second-host reproduction, then local benign state-storage evidence. No live validator or deployment, voting, keys, signing or funds.
