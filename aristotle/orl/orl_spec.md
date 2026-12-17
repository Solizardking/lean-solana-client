# On-chain Reinforcement Learning — formal properties (O-series)

Companion to `aristotle/README.md` + `lean-client_spec.md` (the
L-series, 2026-11-27) and `aristotle/darkpool/darkpool_spec.md` (the
D-series). This file covers the ORL PoC (`Poc/Orl.lean`, branch
`poc-attestations`): a Lean model of the essay "Brave New World: Why
Blockchain + AI?" (Zenodo DOI 10.5281/zenodo.24205980) — Consensus
Learning, the ORL training loop, and the validator network of the
`solana_ai_inference` program.

Every property is grounded in the real Lean functions. Status is
stated per property: **PROVED HERE** (kernel-checked in the shipped
module, zero `sorry`, zero `native_decide`), **TRIAL** (also carried
into `OrlAristotle.lean` with `sorry` for Aristotle to re-derive),
**ASSUMPTION** (relied on, not proved), or **OPEN**.

External contracts stated up front (assumptions, never proved facts):

- SHA-256 collision resistance, where a property needs hash-level
  binding (O7). The encoding-level facts are proved; the step from
  distinct encodings to distinct digests is this assumption.
- The gossip anchor is a caller-supplied parameter. No property
  claims the anchor is honest; the filter theorems are relative to
  the anchor given.
- The Lean kernel is trusted; nothing here says anything about the
  `lsc`-generated x86-64, any on-chain program, or any real training
  run. There has been no on-chain run of this model.

## The properties

- **O1 — Filter soundness (Byzantine/outlier exclusion).** Every
  prediction surviving `kept minConf anchor maxDev` clears the
  confidence floor and lies within the deviation band of the anchor:
  `minConf ≤ p.confidence ∧ p.value ≤ anchor + maxDev ∧
  anchor ≤ p.value + maxDev`. `Poc.Orl.kept_sound`.
  **PROVED HERE · TRIAL (T1).**

- **O2 — Consensus bounds.** For any prediction list, the
  confidence-weighted sum is bounded by the extremal values times
  the total confidence (`weightedSum_le_of_all_le`,
  `weightedSum_ge_of_all_ge`), so the consensus weighted mean lies
  between the survivors' minimum and maximum
  (`consensus_le_max`, `consensus_ge_min`; the lower bound needs
  positive total confidence). **PROVED HERE · TRIAL (T2, T3)** —
  the two weighted-sum lemmas are the trial targets; the consensus
  corollaries are short divisions steps in the shipped module.

- **O3 — Replay-buffer append-only monotonicity.** Appending a
  transition preserves every existing member and never shrinks the
  buffer (`appendTransition_mem_self`, `appendTransition_mem_mono`,
  `appendTransition_length`, `appendTransition_length_mono`).
  **PROVED HERE.**

- **O4 — Replay reward conservation.** After an append, the buffer's
  total reward is exactly the old total plus the appended step's
  reward: `totalReward (appendTransition buf t) = totalReward buf +
  t.reward`. `Poc.Orl.totalReward_append_single`.
  **PROVED HERE · TRIAL (T4).**

- **O5 — Checkpoint opening.** A checkpoint verifies against its own
  SHA-256 commitment: `verifyCheckpoint cp (commitCheckpoint cp) =
  true`. `Poc.Orl.verifyCheckpoint_self` (via `bytesEq_self`).
  **PROVED HERE.**

- **O6 — Validator gates.** `becomeValidator` succeeds only at or
  above `minStake` and records the stake and wallet exactly
  (`becomeValidator_stake`); below the minimum it returns `none` —
  the program's `InsufficientStake` (6004) — 
  (`becomeValidator_insufficient`). `submitData` binds the given
  `data_hash` and starts unvalidated (`submitData_binds_hash`).
  **PROVED HERE.**

- **O7 — Hash-level checkpoint binding.** Distinct checkpoints have
  distinct commitments. This is O5's encoding composed with SHA-256
  collision resistance. **ASSUMPTION** — stated, not proved; the same
  assumption `Poc.DarkPool` makes (its D7).

- **O8 — Attribution exactness.** A successful `rateData` attributes
  exactly `qualityScore * termRewardRate`, stores that product in
  the submission's `termReward`, marks it `validated`, and leaves
  `dataHash` unchanged. `Poc.Orl.rateData_attribution`.
  **PROVED HERE · TRIAL (T5).**

- **O9 — Rating rejection / no double attribution.** A score above
  100 is rejected (`rateData_rejects_high`; the program's
  `InvalidQualityScore`, 6000), and an already-validated submission
  cannot be rated again (`rateData_no_double`). **PROVED HERE.**

- **O10 — Ledger conservation.** Total attribution over a ledger is
  the exact sum of the per-rating attributions, and appending one
  rating adds exactly its attribution:
  `totalAttribution (rs ++ [r]) = totalAttribution rs +
  attribution r`. `Poc.Orl.totalAttribution_append_single`.
  **PROVED HERE · TRIAL (T6).**

- **O11 — Proportional-share bound.** A participant's share
  `pool * contribution / totalContribution` never exceeds the pool
  when the contribution is no larger than the total
  (`shareOf_le_pool`). **PROVED HERE.**

- **O12 — Predictions-only privacy.** A `Prediction` has no field
  capable of carrying raw data or model weights. This is a
  construction fact about the model's type, **not a proved privacy
  property of any real system** — stated here so it is never
  silently promoted. **OPEN / BY CONSTRUCTION.**

## Trial targets in `OrlAristotle.lean`

T1 `kept_sound` · T2 `weightedSum_le_of_all_le` ·
T3 `weightedSum_ge_of_all_ge` · T4 `totalReward_append_single` ·
T5 `rateData_attribution` · T6 `totalAttribution_append_single`.
T1/T4/T6 are decomposition proofs (short in the shipped module);
T2/T3 are list inductions with a distributivity step; T5 is a
case-split on the rating gate. All six are already proved in
`Poc/Orl.lean` with zero `sorry`.
