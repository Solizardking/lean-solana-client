# Lean Solana Client × Crust — integration P0

The Lean Solana Client keeps its existing Lean 4 compiler (lsc), proofs,
historical receipts and networking research intact. Crust becomes an executable
source language in the client research tree, beginning with a small pure
bookkeeping module. This is not a replacement validator.

## Reproduce

Use a clean, local checkout of [Crust](https://github.com/Solizardking/Crust/tree/a9c683613291ec78ea87a199f3b925603d914d44)
at the pinned revision (compiler source hash checked automatically).
From the client repository root:

```sh
python3 research/crust-integration/replay.py --crust-root /path/to/Crust
```

The replay compiles batch_summary.crust to Python using the actual Crust
compiler, checks a deterministic second emission, and compares both the
Crust reference interpreter and generated code against an independent integer
oracle. No network, credentials, wallet, keys, signing, or deployment.

- 3,825 fictional bounded count cases, 7,650 comparisons, zero mismatches.
- Two fresh receipts identical; see receipt.json for exact source, compiler,
  generated-code and fixture hashes.
- Only the three pure counting functions are exercised. Host orchestration is
  Python, not native machine code. The count labels are synthetic, not
  authenticated Solana entries, shreds or transactions. No Lean kernel check
  was run for this new module, and no validator claim follows.

## Path toward a Crust-native client

| Phase | Work | Evidence gate |
|---|---|---|
| P0 (this PR) | Executable .crust client bookkeeping | Two backend/oracle parity, deterministic receipt |
| P1 | Expand pure typed host arithmetic and receipt summaries | Compare with separately authored Lean model; kernel-check Lean statements |
| P2 | Evaluate supported native host code generation and ABI | Reproducible offline x86-64 object, agreed checked-arithmetic semantics and size/latency |
| P3 | Integrate approved native modules with the existing Lean host research | Independent pinned local fixture reproduction, no live network activity |
| P4 | Review architecture and supported surface before any runtime expansion | Document unsupported features, version pins and measured correctness |

The existing [Crust Client research preview](https://github.com/Solizardking/Crust/tree/a9c683613291ec78ea87a199f3b925603d914d44/research/crust-client)
is a separate local sBPF/LiteSVM experiment. Its receipts do not establish
correctness of this host module; neither project's prior results automatically
transfer. Future native host work requires its own reviewed compiler support.
