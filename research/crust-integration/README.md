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

## P1 follow-up: native host feasibility and Lean specification candidate

The isolated `host_feasibility.py` experiment lowers **exactly the pinned typed
IR** of the three counting functions to a hand-written LLVM template. It is not a
general Crust host backend. Use the existing host emitter from Crust draft
[PR #500](https://github.com/Solizardking/Crust/pull/500), pinned to
`73fa9fd5b8a0aecea1f52ca8fbb7a23b86437633` (the script checks the emitter
SHA-256 before importing). No install, network or download is performed by the
replay. With that exact local emitter, LLVM 17, GCC and Linux x86-64:

```sh
python3 research/crust-integration/host_feasibility.py \
  --crust-root /path/to/Crust --llvm-emitter /path/to/compile_host.py
```

The recorded host run matched 3,825 cases per optimization level (7,650 native
calls, zero mismatches), including u64 endpoints. O0 object 1,008 bytes, O3
object 672 bytes; both generated twice byte-identically. The full host receipt
also reproduced on a second run. These sizes are relocatable objects, not client
executables or compute-unit measurements. No speed comparison is claimed.

`BatchSummary.lean` is a separate candidate specification over natural
numbers, with proposed theorems for the three functions. The Lean toolchain
was unavailable here: these statements have **not** been kernel checked.
Use the client's pinned Lean toolchain to check the candidate, and separately
establish a theorem relating the u64 source semantics to this model; a Lean
model proof alone would not prove the emitted LLVM object.

## P2: bounded standalone offline CLI

The native feasibility module is now linked into a static Linux x86-64
executable. The C wrapper parses unsigned decimal counts and displays JSON;
all three count computations are from the pinned Crust typed IR via the
fixed LLVM lowering. This is a functional CLI for this bounded offline scope,
not a Solana network or validator implementation.

```sh
python3 research/crust-integration/build_client.py \
  --crust-root /path/to/Crust --llvm-emitter /path/to/compile_host.py \
  --out /tmp/crust-client
/tmp/crust-client summary 192 160
/tmp/crust-client counts 192 160 32
python3 research/crust-integration/client_smoke.py /tmp/crust-client
```

Observed: 3,600 valid CLI cases, seven malformed command-line inputs correctly
rejected, zero mismatches, two identical 758,616-byte static ELF builds on
the recorded toolchain. The executable includes the static C runtime, so its
size is not comparable to the 672-byte relocatable object.

`GeneratedBatchSummary.lean` is generated from the actual .crust source using
the checked-u64 Lean backend introduced in Crust
[#302](https://github.com/Solizardking/Crust/pull/302). The build checks that
the checked-in generated source equals a fresh translation. The independent
Nat specification and compiler-generated checked-u64 model still require
kernel verification and a correspondence theorem, and neither establishes
native object correctness on its own.

Related prior research: [CL-04 Agave host arithmetic](https://github.com/Solizardking/Crust/pull/583)
tested a separate commission arithmetic port; [OpenClawd Agent Kit #9](https://github.com/Solizardking/OpenClawd-agent-kit/pull/9)
replaced the old policy core with Crust models. The client does not inherit
their proof results. The native linker experiment uses no new cryptography,
transport, ledger execution or voting. A finished Solana client requires
separate milestones for portable backend coverage, execution semantics,
state storage, interoperability, independent correctness review and release gates.
