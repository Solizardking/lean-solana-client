# SolanaOS Kit (`sos`): what it adds to lean-solana-kit

SolanaOS is the public brand; Musebook is the provider; Clawd is the mascot. Upstream: MidTermDev/lean-solana-kit v0.1.0 (Apache-2.0), kept
whole under `Kit/`, `Spec/`, `scripts/`. Assumptions in one place: [`ASSUMPTIONS.md`](../ASSUMPTIONS.md).

## Calls to other programs, with the callee written down

lean-svm answers `sol_invoke_signed_c` with `SvmState.cpiHandler`, an arbitrary function. The kit (and lean-amm)
therefore assume what the System and token programs do. `Sos/` writes the callee down and proves the assumptions:

| file | what it proves |
|---|---|
| `Sos/Handler.lean` | `sosHandler pid cs`: Agave's signer rule (caller signers or `create_program_address` of the passed seeds), then System `Transfer`/`CreateAccount`/`Allocate`, SPL Token and Token-2022 `Transfer`/`TransferChecked`/`MintTo`/`Burn`, SPL Memo v2/v1 |
| `Sos/Specs.lean` | the kit's `TransferCheckedSpec` (both token ids, all mints), `MintToSpec`, `BurnSpec`, `AllocateZeroSpec`, `AgaveSigners` hold of `sosHandler`; new `SystemTransferSpec`, `TokenTransferSpec`, `CreateAccountSpec`, `MemoSpec` stated and proven |
| `Sos/CpiContents.lean` | the kit's `CpiSeesContents` (and lean-amm's `SerialInfo` form) is **false** of lean-svm's `defaultCpiHandler` |
| `Sos/Respects.lean` | `CpiRespects` (answers from contents, for invocations laid out as callers do) holds of `sosHandler`; `invoke_agree_wf`, the per-call lemma a bytecode CPI proof needs |
| `Sos/SystemCall.lean` | lean-svm's `systemTransfer`, byte by byte: `LamportsMoved` (exact amount, nothing else written); `checkSystemProg` |
| `Sos/Memo.lean` | `memo` / `memoV1` / `memoSigned`: the memo is UTF-8, no byte outside the helper's stack frame changes, and the signer is one the transaction signed |
| `Sos/Instances.lean` | the kit's `transferTokens`, `transferTokensSigned` (PDA `invoke_signed`), `tokenMintToSigned`, `tokenBurn`, `systemAllocateSigned`, plus `systemTransfer`, with no callee hypothesis: only `s.cpiHandler = sosHandler pid cs` |

### Which CPIs are proven, and at which level

| CPI | handler spec proven | building block proven (source) | LiteSVM, real program | bytecode (`Refines`) |
|---|---|---|---|---|
| System `Transfer` | `sos_systemTransfer` | `systemTransfer_ok(_sos)` | vault op 4 | not proven (G1) |
| System `CreateAccount` | `sos_createAccount` | — (no lean-svm helper) | — | — |
| System `Allocate` (PDA-signed) | `sos_allocateZero` | `systemAllocateSigned_ok_sos` | — | not proven |
| SPL Token / 2022 `TransferChecked` | `sos_transferChecked` | `transferTokens_ok_sos` | vault op 1 | not proven |
| … PDA-signed (`invoke_signed`) | + `sos_agaveSigners` | `transferTokensSigned_ok_sos` (seeds derive the PDA) | vault op 2 | not proven |
| SPL `Transfer` (3) | `sos_tokenTransfer` | — (no lean-svm helper) | — | — |
| `MintTo` (PDA-signed) | `sos_mintTo` | `tokenMintToSigned_ok_sos` | — | not proven |
| `Burn` | `sos_burn` | `tokenBurn_ok_sos` | — | not proven |
| SPL Memo v2 | `sos_memo` | `memo_ok(_sos)` | vault op 3 (+ `tests/devnet-memo.mjs`) | not proven |
| SPL Memo v1 | `sos_memo1` | `memoV1` (same `memoSigned_ok`) | — | — |

`templates/vault` puts them together: `entrypoint_ok_sos` proves the whole program (init, deposit, PDA-signed
withdraw, memo, lamport payment) with nothing assumed about the programs it calls beyond `sosHandler`.

## `sos` (bin/sos; `lsk` still works)

* `sos new <name> [program|vault]`: projects require this repository (`subDir = "sos"`).
* `sos prove [--json]`: also writes `build/prove/status.json`
  (`{program, so, size, sha256, source: {ok, axioms}, bytecode: {status, theorem, reason}}`) for lean-prover,
  Clef and CI. Fixed: the kit is found for git (with `subDir`) and path requires, so the counter template now gets
  `bytecode: PROVEN` (upstream `lsk prove` reported NOT PROVEN for a path require).
* `sos hash-check dump.so`: the build on chain (`solana program dump`) is the one `Proof/Built/<n>.lean` was
  generated from: same sha256 (zero padding past the ELF allowed), and regenerating `Built.<n>` gives the same file.
