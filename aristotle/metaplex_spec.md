# Metaplex slice: Aristotle prep record

Branch `metaplex-aristotle-prep`, prepared 2026-12-04 (America/New_York).
Nothing uploaded, nothing submitted, zero credits spent.

## Status

- Rebased onto master `3617465`, which brings in the Certificates, Gallery
  and Vectors modules and the extra Registry and Winternitz fixtures.
  Master's `Smoke.lean` deletion is reverted on purpose: Smoke is kept as the
  quick sanity check.
- `lake build Metaplex`: passes with 0 errors, 0 warnings and 0 `sorry`.
  `proofs/{MetaplexCore,AgentRegistry,WinternitzAgents,Certificates}.lean`
  still check against the upgraded modules.
- Toolchain: `leanprover/lean4:v4.36.0`, unchanged. There are no dependencies
  (no Mathlib), so nothing needed a bump.
- Trust base: `#print axioms` on the headline theorems lists only `propext`,
  `Classical.choice` and `Quot.sound`. No `native_decide`, `bv_decide`, custom
  `axiom` or `sorry`.
- **Aristotle cannot take this yet.** Harmonic's FAQ (checked 2026-12-04)
  says a Lean-only project gets no verification, only an unsupported-language
  notice, and that Lean support returns "in the coming months". Submitting
  now would spend credits for that notice. Every property below is already
  kernel-checked locally, so a future Aristotle run would be an independent
  re-check (or a run on generalisations, listed at the end), not a source of
  missing proofs.

## Model boundary (assumptions, not proved facts)

- PDAs are modelled as seed concatenation: no SHA-256, no bump, no off-curve
  check.
- The CPI from the Agent Identity program into MPL Core is assumed to succeed
  once the modelled checks pass. The AgentIdentity plugin's lifecycle hooks,
  rent, and account sizes are not modelled.
- The ERC-8004 JSON is off-chain. `Erc8004Doc.wellFormed` and `docBindsTo`
  are client-side checks, and the program never reads the document.
- The Winternitz hash is a toy 32-bit mixer. `H_injective_on_words` proves it
  is a permutation, so the model makes **no** unforgeability claim. What is
  proved is the combinatorial reduction: a forgery yields a chain preimage.

## Properties (all proved)

Core (`Metaplex/Core.lean`)
- `assetSignerPda_injective`: distinct assets get distinct asset-signer seeds.
- `effectiveRoyalties_asset_override` / `_fallback`: an asset plugin beats the
  collection plugin; without one, the collection's plugin applies.
- `transfer_ok_iff`: exact characterisation of the royalty gate.
- `transfer_outsider_rejected`: a program outside the rule set is rejected.
- `transferAsset_requires_owner`: only the owner can transfer.
- `transferAsset_frozen_rejected`: a frozen asset never transfers.
- `transferAsset_respects_royalties`: a successful transfer passed the
  royalty gate and the collection check.
- `transferAsset_effect`: a transfer changes `owner` and nothing else.
- `updateAsset_immutable`: `UpdateAuthority.none` means no update, ever.
- `updateAsset_requires_authority`: only the resolved update signer can
  update.
- `updateAsset_preserves_control`: an update never changes owner, collection,
  freeze, update authority or address.
- `owner_cannot_update_unless_authority`: ownership alone does not grant
  update rights.

Registry (`Metaplex/Registry.lean`)
- `registerAgent_no_double`, `registerIdentityV1_no_double`: a second
  registration of an asset fails.
- `registerIdentityV1_requires_authority`: success implies the collection (or
  address) update authority signed, the collection matched, and the URI is
  non-empty.
- `registerIdentityV1_binds`: after success, the asset resolves to an identity
  with the asset's owner, the URI and an empty token.
- `registerIdentityV1_extends`: registration only appends.
- `mintAndRegister_collection_ok`: mint-and-register succeeds for a fresh
  asset signed by the collection authority (completeness).
- `delegateExec_requires_owner`: only the owner delegates, and only to an
  existing executive profile.
- `executeAs_ok_iff`: execute is allowed exactly when a delegation exists.
- `revokeExec_blocks_execute`: after a revoke, execute fails.
- `revokeExec_requires_owner_or_exec`: a revoke needs the owner's or the
  executive's signature.
- `setToken_once`, `unsetToken_never_ok`, `registerExecutive_no_double`.
- `step_preserves_Inv`: every instruction preserves one identity per asset,
  one profile per authority, and no dangling delegations.
- `step_preserves_token`: a set token survives every instruction.
- `step_preserves_identity_binding`: the recorded owner and URI never change.
- `reachable_Inv`, `reachable_unique_identity`: over any history from empty,
  there is no double registration.
- `sampleDoc_wellFormed`, `sampleDoc_binds`: the sample ERC-8004 document
  checks.

Winternitz (`Metaplex/Winternitz.lean`)
- `verify_sign_correct`: an honest signature verifies for every 5-chain key
  and every valid message.
- `verifyChains_sound`: what an accepted signature satisfies, chain by chain.
- `verify_rejects_wrong_length`: e.g. a 64-byte Ed25519 blob is rejected.
- `checksum_domination`: for distinct valid messages, some digit strictly
  drops (the W-OTS lemma).
- `H_injective_on_words` (with the explicit inverse `Hinv`) and
  `hashN_injective_on_words`.
- `forgery_needs_chain_preimage`: a forgery yields a k ≥ 1 step chain
  preimage of an honest signature entry.
- `authorize_consumed`, `consumed_key_never_reused`: one-time use across
  fund moves and actions.
- `moveFunds_ok`: valid signature over exactly (amount, dest), exact debit,
  key consumed. Also `performAction_ok`, `*_marks_used`, `moveFunds_used_mono`.

## Extensions (`Metaplex/Extensions.lean`, 2026-12-05): proved with our own prover

The two generalisations that used to be listed here are now stated and proved.
Statements were written first with `sorry`. Our `lean-prover` ran
DeepSeek-Prover-V2-7B on the Mac's MLX server at 127.0.0.1:8080, with a
75 s budget per hole; the run took about 19 min. It closed 4 of the 14 holes:
`iter_add`, `encodeBE_length`, `coreTransfer_reg` and
`delegateLive_requires_live_owner`. The other 10 were proved by hand, and so
was one extra helper, `checksum_le_of_dominates`. `lean-prover verify` with
`--original` accepts the file, 0 statements changed, standard axioms only.

- General W-OTS (width w, n digits, L checksum digits written most
  significant first, any hash step): `checksum_domination` (needs
  n·(w−1) < w^L), `verify_sign`, `encodeBE_lex`, and `instance_matches`
  (the w=16, L=2 instance equals `Winternitz.allDigits`).
- Delegations after a Core transfer: `stale_delegation_survives` and
  `new_owner_cannot_delegate` are *findings about the snapshot model*: the
  registry's `owner` is a snapshot from registration. Fixes:
  `delegateLive_requires_live_owner` (delegate against the live Core owner)
  and `hook_clears_execution` (a Transfer hook clears delegations). Concrete
  `decide` witnesses show both findings occur. The live Agent Tools program
  has not been checked against either behaviour.

## Next command (do not run without the dev's per-project go)

The Aristotle CLI is not installed on the Mac (`aristotle` is not on PATH).
Once it is installed, and only after the dev approves:

    aristotle submit "Re-check the Metaplex Core / Agent Registry / Winternitz Lean slice; see aristotle/metaplex_spec.md" \
      --project-dir <staged-dir> --name lean-solana-client-metaplex --dry-run

`--dry-run` sends nothing. A real submit (without `--dry-run`) waits for
Harmonic's Lean support, then a secret scan of the staged files, a dry-run
line that matches them, and the dev's explicit go.
