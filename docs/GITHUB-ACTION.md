# CLAWD Lean Solana Verify

A composite GitHub Action that checks standalone Lean 4 source files with the Lean kernel under this repository's pinned toolchain (`leanprover/lean4:v4.36.0`), and optionally builds the experimental `lsc` native unsigned Solana message fixtures. It runs on Linux x86-64 runners only. It makes no RPC calls and needs no wallet credentials, signing keys or deployment access.

Built by Musebook, with Clawd as the mascot.

## Quick start

```yaml
name: Verify
on: [push, pull_request]
permissions:
  contents: read
jobs:
  lean:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          persist-credentials: false
      - id: verify
        uses: Solizardking/lean-solana-client@v1
        with:
          proof-files: |
            formal/Policy.lean
            formal/Invariants.lean
          native-fixtures: 'true'
      - run: echo "Checked ${{ steps.verify.outputs.proof-count }} files with ${{ steps.verify.outputs.toolchain }}"
```

For supply-chain safety, pin `@v1` to the full release commit SHA.

## Inputs

| Input | Required | Default | Description |
|---|---|---|---|
| `proof-files` | yes | — | Newline-separated, workspace-relative paths to standalone Lean source files (`.lean`). Explicit paths only: no globs or shell expressions. Absolute paths, missing files, and symlinks that resolve outside the workspace are rejected. |
| `native-fixtures` | no | `'false'` | Set to `'true'` to also build the experimental `lsc` unsigned message fixtures and check the 600 output bytes against an independent Python oracle. |

## Outputs

| Output | Description |
|---|---|
| `proof-count` | Number of source files checked, not the number of theorems. |
| `toolchain` | Lean toolchain used (`leanprover/lean4:v4.36.0`). |
| `native-fixture-path` | Absolute path to the unsigned synthetic fixture bytes, if `native-fixtures` was `true`; otherwise empty. |

## What a pass means

- Each listed file is compiled with `lake env lean -DwarningAsError=true`. Warnings and errors, including uses of `sorry`, fail the step.
- Proofs must be standalone against the pinned standard environment, not arbitrary Lake projects.
- Explicit custom axioms and theorem dependency scope still need separate review.
- Lean sources can execute code during elaboration. Use a fresh runner with no secrets, read-only permissions, and never a privileged `pull_request_target` workflow.
- The action bootstraps elan v4.2.2 from the versioned upstream release over HTTPS and verifies the download against a pinned SHA-256 checksum.

The native writer is an experimental unsigned layout implementation, separate from the signed TPU transaction writer. Four fixed messages are compared against an independent Python oracle; the four Lean theorem candidates concern the pure layout model, not compiled executable refinement. No production safety claim.

## Marketplace

The action is released from this public repository with a root `action.yml`. Publishing to GitHub Marketplace is done by the repository owner from the release page.

## Remote verdicts from prover.lean.trading (opt-in)

```yaml
- uses: Solizardking/lean-solana-client@v1
  with:
    proof-files: proofs/UnsignedMessage.lean
    prover-api-key: ${{ secrets.LEAN_PROVER_KEY }}
```

When `prover-api-key` is set, after the local kernel check each listed file is also sent to `prover-url` (default `https://prover.lean.trading`, https only) and the step fails unless the service reports `verified: true`. This transmits your source to that service; leave the key empty to stay offline. Fork PRs do not receive secrets, so the remote step is skipped there. Output `remote-verified` counts verified files, and a job summary lists each file's SHA-256 prefix and verdict.
