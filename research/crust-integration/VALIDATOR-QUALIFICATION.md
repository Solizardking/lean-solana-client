# Shared Crust and Lean client qualification

The [Crust CV-15 draft](https://github.com/Solizardking/Crust/pull/1095)
records a Mac reproduction at `390a170a2c16175aea30bd5ada79d994cccc4cda`:
three bounded initial-snapshot fixtures (empty blocks, ordinary transfers,
compiled fictional inventory calls), 51 bank commitments, 16,776 represented
account comparisons, 160 signed local transactions. Initial snapshots are
reference-supplied. Later reference state and parent hashes are not used for
candidate execution. These are not results of the Lean client's own runtime.

The Lean client [P0–P2 draft](README.md) has separately recorded counting model,
native x86-64 fixture and Lean kernel evidence. Preserve those claims and
their boundaries. The [transcript comparison tooling](../../docs/REPLAY-PARITY.md)
is a separate offline verifier, not a ledger executor.

## Cross-platform checkpoints

- Reproduce the existing bounded Crust suite using the same reference revision,
  locked Agave 4.5.2 diagnostic and pinned toolchains on Linux ARM64 and macOS.
  Record architecture and each local executable hash separately.
- Independently rebuild the Lean 4.36.0 proof artifacts on Linux ARM64.
  Reproduce the existing x86-64 native host experiment on a suitable Linux
  x86-64 machine; ARM64 proof checks do not qualify the x86-64 executable.
- Establish a shared evidence manifest with explicit input provenance, distinct
  producer identity, scopes, supported capabilities and reviewed receipts.
  Do not relabel a Crust receipt as a Lean execution transcript.

## Release decision

The [Crust runtime matrix](https://github.com/Solizardking/Crust/blob/fb7cbcb56e6ded7d1a40d40e03022f06bff4dd35/research/cv15/RUNTIME-COVERAGE.md)
lists open work for runtime coverage, independent initialization, bank state,
storage and consensus. The Lean client requires its own independent execution
and reviewed interoperability evidence, not just an adapter to a reference.

Both tracks remain experimental. Devnet read-only observation, private
ordinary conformance rehearsal, devnet validator qualification and mainnet
release are distinct decisions. No public votes, credentials, funding or
deployment are authorized or implied by this document.

## Owner Linux ARM64 reproduction (Dec 28, 2026)

At Lean client commit `43c1dfbeb348116b1f6c36a94f2d0d8bc0a3e375`, the owner compiled BatchSummary, GeneratedBatchSummary and BatchCorrespondence to fresh temporary objects with warnings-as-errors, then ran leanchecker on all three. Lean 4.36.0, aarch64-unknown-linux-gnu, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The printed axiom dependencies: remaining_correspondence [propext, Quot.sound]; complete_correspondence [propext]; count_correspondence [propext, Quot.sound]. Command chain completed. This establishes the three bounded model correspondence results, not executable-level refinement.

Separately, the Crust CV-15 bounded suite reproduced the same counts on the owner's Linux ARM64 and macOS machines. See [Crust state evidence](https://github.com/Solizardking/Crust/blob/d369db1815607d96eaddb8d512c50223a0343b98/research/cv15/STATE-SCOPE.md). No Lean full-runtime or voting claim follows.
