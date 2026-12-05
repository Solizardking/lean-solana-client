# Assumptions: what the SolanaOS Kit's CPI results rest on

Every theorem below is kernel-checked and prints `[propext, Classical.choice, Quot.sound]` under `#print axioms`
(no `sorry`, no `ofReduceBool`, no `bv_decide`/`native_decide` anywhere in `Sos/` or `templates/`).
What a theorem *assumes* is in its statement; this file lists every such assumption in one place.

## The named assumptions

| id | assumption | where it appears | status |
|---|---|---|---|
| **H1** | `hH : s.cpiHandler = sosHandler pid cs`: the runtime answers calls to other programs as our Lean model does (System, SPL Token, Token-2022, SPL Memo v1/v2, Agave's signer rule) | every `*_ok_sos` theorem, `templates/vault` `entrypoint_ok_sos` | **assumed** (model fidelity). Evidence: `templates/vault/tests` runs the same calls against the real programs in LiteSVM for SPL Token `TransferChecked` (plain and PDA-signed), SPL Memo v2 and System `Transfer` (22/22 checks, incl. refusals: wrong signer, wrong decimals, overdraw, invalid UTF-8, unsigned memo, wrong program id). `MintTo`, `Burn`, `CreateAccount`, `Allocate`, SPL `Transfer` and Memo v1 are modelled and proven but not yet exercised in LiteSVM here |
| **H1′** | instead of H1, the per-program specs `TransferCheckedSpec`, `MintToSpec`, `BurnSpec`, `AllocateZeroSpec`, `AgaveSigners`, `SystemTransferSpec`, `MemoSpec` (the "CpiSpec" form) | `systemTransfer_ok`, `memo_ok`, the kit's `*_ok`, vault `entrypoint_ok` | **assumed** in those statements; each is **proven** of `sosHandler` (`sos_transferChecked`, `sos_mintTo`, `sos_burn`, `sos_allocateZero`, `sos_agaveSigners`, `sos_systemTransfer`, `sos_memo`, `sos_memo1`) |
| **H2** | model omissions: delegates, frozen accounts, close authorities, Token-2022 extensions (transfer fees, hooks), rent exemption, the System program's owner check on the funder, self-transfers, compute-unit limits | `Sos/Handler.lean` header | **not modelled**. A run that depends on them is outside H1 |
| **H3** | layout facts the loader guarantees: accounts above the stack (`AboveStack`), balances apart (`Kit.Apart`), data ≤ 10 MiB, instruction data above the stack (`Layout`, `Layout2`), infos laid out by a caller (`WF`) | statements of the building-block and vault theorems | **assumed** (true of every input the runtime serializes; same kind as the kit's and lean-amm's) |
| **H4** | runs that finish (partial correctness) | `Refines`, `Halts` (kit) | **same as kit and lean-amm** |
| **G1** | bytecode-level refinement of a program that makes a CPI | — | **gap**: `refine_auto` does not handle CPI (Spec/AUTO.md); `sos prove` on `templates/vault` reports `NOT_PROVEN` (the prover runs out of memory). `invoke_agree_wf` is the per-call lemma such a proof needs, with its hypothesis discharged for `sosHandler`; the automation is not written |

## Side by side with lean-amm `bytecode_ok` (AmmProofs/Deployed.lean)

| lean-amm hypothesis | lean-amm | SolanaOS Kit |
|---|---|---|
| `CpiSeesContents env.cpiHandler` | assumed | **proven false** of lean-svm's `defaultCpiHandler`, both the kit's and lean-amm's (`SerialInfo`) forms (`not_seesContents_default`, `not_seesContents_default_serial`). Replaced by `CpiRespects` (same conclusion, for invocations laid out as callers do), **proven** of `sosHandler` (`sos_respects`); `invoke_agree_wf` is the drop-in for `Spec.invoke_agree` |
| `CpiLensBounded`, `CpiKeepsLens` | assumed | not used by our results; not discharged (open) |
| `TransferCheckedSpecFor MintHarmless … tokenProgramKey` | assumed | **proven** of `sosHandler` for every mint (`P = True`), H2 aside |
| `TransferCheckedSpecFor MintHarmless … token2022Key` | assumed | **proven** of `sosHandler` (extensions not modelled: H2) |
| `MintToSpec`, `BurnSpec` | assumed | **proven** (both token ids) |
| `AllocateZeroSpec` | assumed | **proven** |
| `AgaveSigners` | assumed where used | **proven** |
| (System transfer, create_account, SPL `Transfer`, Memo) | — | specs stated and **proven** of `sosHandler` (`sos_systemTransfer`, `sos_createAccount`, `sos_tokenTransfer`, `sos_memo`, `sos_memo1`) |
| halting runs only | yes | yes (H4) |
| native-code axioms | lean-svm's `bv_decide` lemmas (`_native.bv_decide.ax_*`, per lean-amm's scripts/Axioms.lean) | **0** `ofReduceBool` / native axioms |
| bytecode refinement with CPI | yes, by ~12k lines of hand proof, under the hypotheses above | **no** (G1); our CPI results are source-level |
| deployed-artifact link | Lean Verify | Lean Verify plus `sos hash-check` (the sha256 of a `solana program dump` equals the one `Proof/Built/<n>.lean` was generated from, and regenerating `Built.<n>` from it gives the same file) |

The trade: lean-amm proves its compiled AMM against its source under seven unproven handler hypotheses (one of
which, `CpiSeesContents`, cannot hold of lean-svm's own handler). We prove those hypotheses (or a satisfiable
replacement) of a written-down handler, so source-level CPI theorems need only H1, but we do not yet have the
bytecode-level CPI refinement.
