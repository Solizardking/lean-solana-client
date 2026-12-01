# Attestations PoC — SAS rewritten in Lean, updated for dark DeFi (2026-11-30)

Dev ask (2026-11-30 ~12:54 EST): rewrite https://solana.com/developers/docs/tools/attestations
(the Solana Attestation Service) in Lean, "even more updated for dark DeFi".

## What was built

Branch `poc-attestations` (off master 415781b) in lean-solana-client. Nothing
committed, pushed, or deployed; no pre-existing working-tree change touched.

- `Poc/Attestations.lean` — 924 lines. Layer A = vanilla SAS (Credential with
  authorized signers, Schema with typed fields, Attestation with subject /
  optional token account / expiry / revocation; `issue` gated on signer
  membership + schema conformance; `verify` soundness). Layer B = dark DeFi:
  `PrivateAttestation` on-chain record stores ONLY a SHA-256 commitment +
  per-field hashes (no plaintext field, by construction); selective
  disclosure (`verifyDisclosure`); nullifier one-show presentation
  (`present`); dark-pool gate (`darkGate`, disclosed tier ≥ 2). Demo driver
  `Poc.Attestations.demoMain`.
- `Poc/AttestationsExe.lean` — thin exe root (DarkPoolExe pattern).
- `lakefile.lean` — appended `lean_exe «poc-attestations»`.
- `poc/web/attestations.html` — PoC page in darkpool.html's style (SAS
  concepts, dark updates, theorem table with PROVEN / ASSUMPTION / NOT
  MODELED tags, real demo transcript) + a card in `poc/web/index.html`.

## Verification (independently re-checked in the main chat)

- `lake build poc-attestations` exit 0; all other PoC exes still build.
- Demo: **20/20 checks PASS, RESULT: PASS** (public issue/verify, unauthorized
  + non-conforming rejects, private issue, disclosure incl. wrong-value and
  out-of-range rejects, present accept, double-present reject, darkGate
  tier-3 accept / tier-1 reject, expired + revoked rejects, commitment
  binding). Demo commitment `77ec0a43…`, nullifier `80298894…`.
- **31 theorems, zero `sorry`, zero `native_decide`** (grep clean).
- One honest weakening: disclosure soundness is stated in `bytesEq` (hex)
  form — the repo's own convention (DarkPool `settle_opens` does the same);
  hash-level binding = SHA-256 collision resistance, labelled ASSUMPTION.
  No ZK (disclosure reveals the one field — selective disclosure by design),
  no ed25519 (signer authorization = credential membership); a TEE/ZK
  verifier slots in at `verifyDisclosure`.

## Open

- Not deployed to clawdcompute.us/lean/poc/attestations — held for the dev's
  word (page is staged in poc/web/ and would ship via the usual gateway
  bundle patch).
- Branch uncommitted/unpushed — dev's call, like poc-darkpool.
