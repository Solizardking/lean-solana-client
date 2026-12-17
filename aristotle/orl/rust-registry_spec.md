# solana_ai_inference — Rust-side property spec (R-series, B2) — RESTATED FROM CODE

Status: **spec restated from the real source on 2026-12-05; bundle
staged; dry-run recorded in the package README; NOT SUBMITTED.**
Submission needs the dev's separate explicit per-project disclosure
approval.

## Source basis (code wins — and it changed almost everything)

The program source was located in the dev-approved SSH clone of
`github.com/Solizardking/solana-clawd` (HEAD
`2fe500368fe1bf1f36c3c5c145be891545eb2760`, 2026-11-29):

- Program crate: `programs/programs/solana-ai-inference/`
  (workspace root `programs/programs/`, member crate
  `solana-ai-inference 0.1.0`)
- Single source file: `src/lib.rs` — 1,548 lines.
  `declare_id!("Bg96xPuC3Mt2xnEnQPQBJY8QBqD6J7hn3WgnqDK43pKT")` (line 4).
- Key locations in `src/lib.rs`: `submit_data` line 270,
  `rate_data` line 309, `register_validator` line 715,
  `initialize_model` line 172, `stake_tokens` line 581,
  `slash_validator` line 761; account structs lines ~880–985;
  `RateData` context ~line 1055; `ErrorCode` enum at the end of the
  file (26 variants).
- Dependencies as coded: `anchor-lang 0.30.1` (with
  `init-if-needed`), `anchor-spl 0.30.1`, `solana-program 1.18.20`.
  The workspace `Cargo.toml` sets `[profile.release]
  overflow-checks = true`. (Note: the repo's `Anchor.toml` declares
  toolchain anchor 0.32.1 — the crate manifest, not the toolchain
  file, is what the code compiles against.)

## IDL-vs-code discrepancies (the earlier draft of this spec was IDL-derived; every item below was corrected from code)

1. **Program id.** IDL/essay: `3dLst2E3djtCSwG19mFS3REHxtZPngjyga7iYZLDL5xj`.
   Code: `Bg96xPuC3Mt2xnEnQPQBJY8QBqD6J7hn3WgnqDK43pKT` (`declare_id!`,
   and the same id in `Anchor.toml` for localnet/devnet/mainnet).
2. **Validator registration is named `register_validator`, not
   `become_validator`.** No instruction named `become_validator`
   exists in the code.
3. **R3 attribution does not exist in code.** `rate_data` takes
   exactly one argument, `quality_score: u8` — there is no
   `term_reward` argument, no `term_reward` field on
   `DataSubmission`, no `term_reward_rate` field on
   `ModelRegistry`, and no multiplication of score by any rate
   anywhere in the program. The essay's rule
   "attribution = quality_score × term_reward_rate" is **not
   implemented**. (The Lean model `Poc/Orl.lean` O8 states the
   essay's rule; the Rust code does not.)
4. **Error codes are entirely different.** The IDL's five errors
   (6000 InvalidQualityScore, 6001 UnauthorizedValidator, 6002
   UnauthorizedOracle, 6003 NoRewardsAvailable, 6004
   InsufficientStake) do not match the code. Anchor assigns codes
   sequentially from 6000 in `ErrorCode` declaration order:
   6000 ProtocolPaused, 6001 UnauthorizedAdmin, 6002
   UnauthorizedModelOwner, 6003 UnauthorizedValidator, 6004
   UnauthorizedOracle, 6005 UnauthorizedStaker, 6006
   InvalidQualityScore, 6007 InvalidBps, 6008 StringTooLong, 6009
   InvalidDataSize, 6010 ModelInactive, 6011 ModelNotTrained, 6012
   ModelMismatch, 6013 InvalidInferenceState, 6014 InsufficientStake,
   6015 StakeLocked, 6016 UnstakeAlreadyRequested, 6017
   UnstakeNotRequested, 6018 CooldownNotElapsed, 6019
   InvalidLockDuration, 6020 Overflow, 6021 ZeroAmount, 6022
   FeeTooHigh, 6023 AlreadyValidated, 6024 SelfValidation, 6025
   ValidatorInactive. There is **no `NoRewardsAvailable` variant**.
5. **`claim_stake_rewards` does not exist.** No instruction pays
   staking rewards; `StakeAccount` has no `rewards_claimed` field
   (it has `last_claim_at`, written at stake time and never read for
   a payout), and the constant `REWARD_BASE_RATE_BPS = 10` (line 35)
   is **dead** — defined, never used.
6. **`ModelRegistry.validation_count` is never incremented.** It is
   initialised to 0 in `initialize_model` and never written again;
   `rate_data`'s context contains no model account at all.
7. **`initialize_model` differs.** Code signature:
   `initialize_model(model_hash, model_type, api_endpoint,
   inference_fee: u64, nonce: u64)` — an `inference_fee`, not a
   `term_reward_rate`; `ModelRegistry` carries `accuracy_bps: u64`
   (not `accuracy: f64`), plus `inference_fee`, `total_inferences`,
   `total_revenue`, `active`, `nonce`, `updated_at`, `bump`.
8. **`submit_data` has a fifth argument `nonce: u64`**, and
   `DataSubmission` carries `nonce`, `validator: Option<Pubkey>`
   and `bump` fields the IDL lacked, and **no `term_reward` field**.
9. **Validator baseline reputation is 100, not 0**
   (`register_validator` sets `reputation_score = 100 //
   Baseline`), and `ValidatorAccount` has `active: bool` and
   `slashed: bool` fields the IDL lacked.
10. **Inference surface differs.** The code has
    `request_inference(input_data, confidence_threshold_bps: u64,
    nonce)` and `submit_inference_result(prediction,
    confidence_bps: u64, processing_time_ms)` — integer bps, not
    the IDL's `f64` confidence values / `make_inference` name.
    There is also a `ProtocolConfig` singleton (PDA seeds
    `[b"config"]`) with a `paused` flag gating most instructions,
    an admin role, and global counters — none of it in the IDL.
11. **Staking instruction is `stake_tokens(amount, lock_duration)`**
    (not `stake_term_tokens`); `StakeAccount` PDA seeds are
    `[b"stake", staker]`, as in the IDL, but its fields are
    `staker, amount, lock_duration, staked_at, unlock_at,
    last_claim_at, unstake_requested_at, bump`.

## The program surface (from code, verbatim names)

Instructions (19): `initialize_protocol(treasury)`, `set_paused`,
`propose_admin`, `accept_admin`, `update_protocol_fee`,
`initialize_model`, `update_model`, `finalize_training`,
`submit_data`, `rate_data`, `request_inference`,
`submit_inference_result`, `fail_inference`, `stake_tokens`,
`request_unstake`, `execute_unstake`, `register_validator`,
`slash_validator`, `record_dna_generation`.

PDA seeds as coded: config `[b"config"]`; model `[b"model",
authority, nonce.to_le_bytes()]`; data `[b"data", submitter,
nonce.to_le_bytes()]`; validator `[b"validator", validator]`;
stake `[b"stake", user]`; inference `[b"inference", requester,
nonce.to_le_bytes()]`; dna `[b"dna", author, dna_hash.as_bytes()]`;
escrow `[b"escrow", model_id]`; vault `[b"vault",
protocol_config]`; validator_vault `[b"validator_vault",
validator]`.

Constants that matter below: `MIN_VALIDATOR_STAKE = 1_000_000`,
`REPUTATION_GAIN = 10`, `MAX_REPUTATION = 10_000`,
`SLASH_RATE_BPS = 500`, `BPS_DENOMINATOR = 10_000`,
`MAX_HASH_LEN = 128`, `MAX_METADATA_LEN = 256`,
`UNSTAKE_COOLDOWN = 172_800` (48 h).

External contracts / assumptions to state up front in any run
(per the Aristotle skill): Anchor's account/PDA machinery and the
SPL Token program's transfer/burn semantics are framework contracts,
not re-verified; the modelled-syscall boundary (sysvars incl.
`Clock`, SHA-256, PDAs, curve-point validation, CPI) is as
Harmonic documents it; `data_hash` is an opaque caller-supplied
string in this program (the program never hashes it), so no
hash-binding assumption is needed or claimed.

## The properties (restated from code)

- **R1 — Validator creation gate.** `register_validator(stake_amount)`
  (lib.rs:715) fails with `InsufficientStake` (6014) for every
  `stake_amount < MIN_VALIDATOR_STAKE (1_000_000)`, before any token
  movement. On success it transfers exactly `stake_amount` from the
  validator's token account to the validator vault (SPL transfer
  CPI), creates the `ValidatorAccount` PDA (seeds `[b"validator",
  validator]`) with `tokens_staked = stake_amount`,
  `validations_performed = 0`, `reputation_score = 100` (the coded
  baseline — not 0), `active = true`, `slashed = false`,
  `joined_at = Clock::get()?.unix_timestamp`, and increments
  `ProtocolConfig.total_validators` by exactly 1 via `checked_add`
  (failure is `Overflow`, 6020). It also fails with
  `ProtocolPaused` (6000) when the protocol is paused.
- **R2 — Score range.** `rate_data(quality_score)` (lib.rs:309)
  fails with `InvalidQualityScore` (6006) for every
  `quality_score > 100`, leaving the `DataSubmission` unchanged.
  Check order in the handler is exactly: `ProtocolPaused` (6000) →
  `InvalidQualityScore` (6006) → `AlreadyValidated` (6023) →
  `SelfValidation` (6024).
- **R3 — What `rate_data` actually writes (replaces the essay's
  attribution property, which this code does not implement).** A
  successful `rate_data(quality_score)` writes exactly:
  `sub.quality_score = quality_score` (stored verbatim),
  `sub.validated = true`, `sub.validated_at = Some(now)`,
  `sub.validator = Some(validator)`, and on the validator account
  `validations_performed += 1` (checked) and `reputation_score =
  min(reputation_score + 10, 10_000)` (checked add, then cap). The
  handler performs **no CPI and transfers no tokens**, and writes
  no other field of any account. Any stronger "attribution"
  statement (e.g. score × a reward rate) is **false of this code**
  and must not be submitted as a property of it.
- **R4 — Validator authorization.** `rate_data`'s context requires:
  the `validator` account is a `Signer`; `validator_account` is
  the PDA at seeds `[b"validator", validator]` with
  `has_one = validator` (mismatch → `UnauthorizedValidator`,
  6003); and the account constraint `validator_account.active`
  (false → `ValidatorInactive`, 6025). A caller with no
  `ValidatorAccount` at that PDA fails Anchor account validation
  before the handler runs. Self-rating is additionally rejected
  in-handler with `SelfValidation` (6024) when
  `sub.submitter == validator`.
- **R5 — No double rating.** A `DataSubmission` with
  `validated = true` cannot be rated again: the handler's
  `require!(!sub.validated, AlreadyValidated)` (6023) fires before
  any write, so `validated_at` and `validator` are written exactly
  once, on the single successful rating.
- **R6 — Submission binding.** `submit_data(data_hash, data_type,
  data_size, metadata, nonce)` (lib.rs:270) creates the
  `DataSubmission` PDA (seeds `[b"data", submitter,
  nonce.to_le_bytes()]`) with `submitter` = the signer and
  `data_hash`, `data_type`, `data_size`, `metadata`, `nonce`
  exactly as passed; `quality_score = 0`, `validated = false`,
  `validated_at = None`, `validator = None`,
  `submitted_at = Clock::get()?.unix_timestamp`. Guards, in order:
  `ProtocolPaused` (6000); `data_hash.len() > 128` →
  `StringTooLong` (6008); `metadata.len() > 256` →
  `StringTooLong` (6008); `data_size == 0` → `InvalidDataSize`
  (6009).
- **R7 — Counter integrity (corrected).** Each successful
  `rate_data` increments the rating validator's
  `validations_performed` by exactly 1 (`checked_add`, else
  `Overflow` 6020, in which case the whole instruction fails and
  no field changes) and adds exactly `REPUTATION_GAIN (10)` to
  `reputation_score`, capped at `MAX_REPUTATION (10_000)` via
  `.min(...)` after a checked add. Failed `rate_data` calls
  increment neither. **`ModelRegistry.validation_count` is not
  touched by `rate_data` (no model account is in its context) and
  is never incremented by any instruction in the program** — the
  IDL-based version of this property is false of this code and is
  replaced by this statement.
- **R8 — No staking-rewards payout exists (corrected).** No
  instruction in the program claims, computes, or pays staking
  rewards: there is no claim handler, no `rewards_claimed` field,
  and `REWARD_BASE_RATE_BPS` is an unused constant. The only
  outflows from staking-related vaults are (a) `execute_unstake`,
  which transfers exactly `stake_account.amount` (the recorded
  principal, no more) back to the staker, only after
  `unlock_at` has passed, an unstake request exists, and
  `requested + UNSTAKE_COOLDOWN (172_800 s)` has elapsed, closing
  the stake account and decrementing `total_staked` with
  `saturating_sub`; and (b) `slash_validator` (admin-only via
  `has_one = admin`), which burns exactly
  `tokens_staked * 500 / 10_000` (checked mul, then checked div)
  from the validator vault.
- **R9 — Error classification.** Every failure path of
  `register_validator`, `rate_data`, `submit_data` and
  `execute_unstake` is one of the 26 `ErrorCode` variants (6000–
  6025, listed above) or a named Anchor framework error (account
  validation, signer, CPI/token-program errors). Arithmetic in
  these handlers is checked: counter increments use `checked_add`
  → `Overflow` (6020); the slash computation uses `checked_mul` /
  `checked_div`; the only `saturating_sub` uses in the program
  are `execute_unstake`'s `total_staked` decrement,
  `slash_validator`'s stake/reputation decrements, and the pure
  helper `calculate_quality_score`'s latency penalty. No handler
  panics or aborts on caller-controlled inputs (string lengths are
  bounded by the `MAX_*_LEN` requires before any use).

## Bundle (staged 2026-12-05)

Staging folder `aristotle/orl/bundle-solana-ai-inference/`,
hand-built explicit file list (see the package README for bytes,
hash, secret-scan and dry-run records):

- `solana_ai_inference_spec.md` — this spec, at the crate root.
- `Cargo.toml` — the crate manifest (`solana-ai-inference 0.1.0`).
- `workspace-Cargo.toml` — the workspace root manifest (member
  list + `[profile.release] overflow-checks = true`, which R9
  depends on).
- `Cargo.lock` — the workspace lockfile.
- `src/lib.rs` — the program's only source file (1,548 lines).

Excluded by construction: `target/`, `.git/`, `node_modules/`,
the TypeScript client, tests, deploy scripts, and every other
crate in the solana-clawd repo. **Submission itself needs the
dev's separate explicit per-project disclosure approval** — this
prep does not cover it.
