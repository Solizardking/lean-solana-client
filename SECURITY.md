# Security

**This is research code. Nothing here is audited.**

- The cryptography (SHA-256, SHA-512, ed25519; Phase 1) is written from the specs and tested against the published vectors, but it has **not** been reviewed or audited. Timing behaviour is documented per primitive in `PHASE1.md`: secret-dependent paths are written branch-free, but this has **not** been verified with timing tests or a machine-code audit. Do **not** use it with real keys or real funds.
- The compiler (`lsc`) has no memory reclamation yet, traps on `Nat` overflow past 2^62, and traps on Lean panics. Treat any binary it produces as experimental.
- The repository includes experimental networking and public-chain reads. TPU transfer evidence is local only; the separate gossip client has observed mainnet gossip, and `scripts/attest_programs.py` can read deployed program accounts over RPC without signing or submitting transactions. This project is not a mainnet validator: it does not perform full ledger replay or mainnet voting.

## Reporting
If you find a vulnerability or a miscompilation that could matter for crypto correctness, please open a private security advisory on the GitHub repository (Security → Report a vulnerability) instead of a public issue. Include the Lean source, the `lsc` command line, and the observed vs expected output.
