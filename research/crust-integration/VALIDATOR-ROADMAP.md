# Crust Solana Validator — staged research roadmap

Goal: progressively implement the Solana client in Crust while preserving the existing Lean/lsc evidence and maintaining independent correctness checks. This is a research roadmap, not a claim that a validator exists.

## Evidence today
- Lean/lsc heritage: historical P0–P5 evidence remains under the repository's original phase documents.
- Crust P0–P2: three pure fictional-count functions, generated checked-u64 Lean source, exact-IR-gated host object, standalone offline CLI and deterministic receipts. No general native backend or validator functionality is established.
- Crust cross-project reference: [CL-04](https://github.com/Solizardking/Crust/pull/583), [checked-u64 Lean generator](https://github.com/Solizardking/Crust/pull/302), [Crust Client preview](https://github.com/Solizardking/Crust/tree/a9c683613291ec78ea87a199f3b925603d914d44/research/crust-client), [host LLVM experiment](https://github.com/Solizardking/Crust/pull/500).

## Release gates (proposed)
1. V0: finish checked source/model evidence. Independently kernel check the generated model, document axioms, and prove its relationship to the independent count specification. Reproduce artifacts with a second reviewer.
2. V1: broaden the portable host target and library using benign pure arithmetic, data containers and local synthetic fixtures. Keep typed IR semantics and host ABI reversible, with deterministic cross-platform receipts.
3. V2: isolated execution and storage model. Define a fictional state-transition log, atomic accounting, state snapshots, deterministic restore and independent reference comparisons. Do not claim real ledger compatibility.
4. V3: review the existing Lean/Agave historical evidence and propose a separated, authorized interoperability test plan. Require public specifications, pinned versions and independent reviewers; no network automation or live protocol experiments in this PR.
5. V4: independently reviewed local-only client integration with documented unsupported behavior and resource usage. Production interoperability, consensus and voting need separate design and authorization.
6. V5: external audit and release-readiness decision; no mainnet voting, deployment, live funds, signing or keys on the basis of these research artifacts.

## Acceptance for the next PR
A single offline synthetic state-storage example, fresh reproducible builds, a distinct reference and scoped proof evidence. Each measured metric must specify artifact, environment and scope. No new validator claims until the relevant release gates are independently met.
