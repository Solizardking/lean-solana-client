# Modifications to lean-solana-kit v0.1.0

Apache-2.0 §4(b): files SolanaOS changed or added. Upstream: MidTermDev/lean-solana-kit v0.1.0
(Lean v4.36.0, lean-svm 0b534f9). Everything not listed is upstream, unchanged (Kit/, Spec/, scripts/, docs/kit.md,
docs/getting-started.md, LICENSE, templates/program/Program.lean and tests).

| file | change |
|---|---|
| `lakefile.toml`, `lake-manifest.json` | package renamed `solanaos-kit` 0.2.0; new `Sos` library |
| `bin/sos` | `lsk` renamed `sos`; `new … vault`; kit found for git (with `subDir`), path and upstream requires; `prove --json` and `build/prove/status.json`; `hash-check`; refuses `ofReduceBool`/`sorry` in the refinement |
| `bin/lsk` | now an alias for `bin/sos` |
| `templates/program/lakefile.toml` | requires this repository (`subDir = "sos"`) |
| `NOTICE`, `README.md` | SolanaOS Kit section; MidTermDev attribution kept |
| `Sos/*.lean`, `Sos.lean` | new (SolanaOS Kit): CPI handler model and its proofs (docs/sos.md) |
| `templates/vault/**` | new, derived from lean-amm `RefProgs/TokenVault.lean` and `tests/refprogs` (memo and System ops added) |
| `ASSUMPTIONS.md`, `MODIFICATIONS.md`, `docs/sos.md` | new |
