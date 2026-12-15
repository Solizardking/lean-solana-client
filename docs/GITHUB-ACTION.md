# CLAWD Lean Solana Verify

Release candidate. Linux x86-64 only. A composite action for standalone Lean sources under the client's pinned toolchain, optionally building native lsc unsigned message fixtures. No RPC, wallet credentials, signing or deployment.

After review and release, replace RELEASE_SHA with the exact release commit:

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
      - uses: Solizardking/lean-solana-client@RELEASE_SHA
        with:
          proof-files: formal/Policy.lean
          native-fixtures: 'true'
```

Inputs are newline-separated explicit paths, not shell expressions or globs. Proofs must be standalone against the pinned standard environment, not arbitrary Lake projects. Outputs report source-file count, toolchain, and an optional 600-byte synthetic fixture path. Warnings are errors; explicit custom axioms and theorem dependency scope still require separate review. Lean sources can execute code during elaboration: use a fresh restricted runner with no secrets, read-only permissions, and no privileged pull_request_target workflow. Bootstrap uses a versioned upstream elan release (no independently pinned checksum yet). Pin the released action by commit SHA.

The native writer is a new experimental unsigned layout implementation, separate from the signed TPU transaction writer. Four fixed messages are compared against an independent Python oracle; the four Lean theorem candidates concern the pure layout model, not compiled executable refinement. No production safety claim.

Marketplace publication requires a reviewed public action repository, unique name, release tag, owner agreement and publication through GitHub. Prefer a dedicated action repository if packaging the research repository is unsuitable. CI must pass before release. See https://docs.github.com/en/actions/how-tos/create-and-publish-actions/publish-in-github-marketplace.
