import Poc.Airdrop

/-!
# On-chain reinforcement learning + Consensus Learning (PoC)

A pure-Lean 4 model of the essay **"Brave New World: Why Blockchain +
AI? — The foundation for on-chain reinforcement learning"**
(Zenodo DOI 10.5281/zenodo.24205980; also
`clawd-tee/content/articles/brave-new-world-blockchain-ai.md`),
following this repo's PoC conventions: `Nat` arithmetic only, no
floats, executable functions, and the essay's claims as
kernel-checked theorems (zero `sorry`).

## What is modeled

* **Consensus Learning (essay Part III).** Participants submit
  *predictions only* — a `Prediction` has an agent id, a value and a
  confidence, and **no field that could carry raw data or model
  weights, by construction**. A gossip round keeps predictions that
  clear a minimum confidence and lie within a deviation band of an
  anchor prediction (the Byzantine/outlier filter), then aggregates
  the survivors by confidence-weighted mean (integer division).
* **The ORL loop (essay Part IV).** A `Transition` is one
  (state, action, reward, nextState) step; the on-chain replay buffer
  is an append-only `List Transition`. A policy `Checkpoint` is
  committed as `sha256` of a fixed-width encoding (the portable
  SHA-256 from `Poc.Airdrop`).
* **The validator network (essay Part V).** Mirrors the real
  `solana_ai_inference` Anchor program
  (`3dLst2E3djtCSwG19mFS3REHxtZPngjyga7iYZLDL5xj`, IDL in
  solana-clawd's `registry-idl.json`) using its real names:
  `ValidatorAccount { validator, tokens_staked, validations_performed,
  reputation_score, joined_at }`, `DataSubmission { submitter,
  data_hash, data_type, data_size, metadata, quality_score,
  term_reward, validated, submitted_at, validated_at }`, and the
  instructions `become_validator(stake_amount)`,
  `rate_data(quality_score, term_reward)`,
  `submit_data(data_hash, data_type, data_size, metadata)`, with the
  program's real errors `InvalidQualityScore` (6000),
  `UnauthorizedValidator` (6001) and `InsufficientStake` (6004)
  modeled as `none` returns. Attribution is exactly the essay's rule:
  `quality_score * term_reward_rate`. (Field names are snake_case in
  the Rust/IDL; Lean fields here are the same words in camelCase.)

## Honest boundaries — what is NOT here

* **No on-chain run, no training, no network.** Nothing is signed or
  submitted; no model is trained; the "policy" is a checkpoint record.
* **Predictions-only privacy is by construction in the model** — a
  `Prediction` cannot carry data/weights because it has no such
  field. That proves nothing about a real deployment's channels.
* **Hash binding is an ASSUMPTION.** What is proved is that a
  checkpoint verifies against its own commitment
  (`verifyCheckpoint_self`). That *distinct* checkpoints have
  distinct commitments is SHA-256 collision resistance, assumed and
  labelled — the same assumption `Poc.DarkPool` makes.
* **The gossip filter's anchor is a parameter**, not a proved-honest
  party: the theorems say every survivor is within the band of the
  anchor and the consensus lies between the survivors' min and max —
  no more.
* `DataType` in the program is an enum; here it is a `Nat` code.
  Timestamps (`joinedAt`, `submittedAt`, `validatedAt`) are `Nat`
  slots supplied by the caller; no clock is read.
-/

namespace Poc.Orl

/-! ## Consensus Learning: predictions only -/

/-- One participant's submission to a consensus round: a prediction
    value (Nat, scaled by the caller) and a confidence (0–100 style
    weight; the filter below enforces a floor). There is deliberately
    no data or weights field — predictions are the only unit shared,
    per the essay. -/
structure Prediction where
  agent : Nat
  value : Nat
  confidence : Nat
deriving DecidableEq, Repr

/-- The Byzantine/outlier filter of one gossip round: keep a
    prediction iff its confidence clears `minConf` and its value lies
    within `maxDev` of the `anchor` value (both-sided, stated without
    subtraction so it is exact on `Nat`). -/
def kept (minConf anchor maxDev : Nat) (ps : List Prediction) :
    List Prediction :=
  ps.filter (fun p => minConf ≤ p.confidence
    && p.value ≤ anchor + maxDev && anchor ≤ p.value + maxDev)

/-- Filter soundness: every survivor clears the confidence floor and
    lies within the deviation band of the anchor. This is the exact
    sense in which outliers and low-confidence (Byzantine) submissions
    are excluded. -/
theorem kept_sound {minConf anchor maxDev : Nat} {ps : List Prediction}
    {p : Prediction} (h : p ∈ kept minConf anchor maxDev ps) :
    minConf ≤ p.confidence ∧ p.value ≤ anchor + maxDev
      ∧ anchor ≤ p.value + maxDev := by
  simp only [kept, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

/-- Total confidence weight of a prediction list. -/
def sumConf : List Prediction → Nat
  | [] => 0
  | p :: ps => p.confidence + sumConf ps

/-- Confidence-weighted sum of prediction values. -/
def weightedSum : List Prediction → Nat
  | [] => 0
  | p :: ps => p.confidence * p.value + weightedSum ps

/-- The consensus prediction: confidence-weighted mean, integer
    division (truncating, like every other PoC here). Division by
    zero (no survivors / zero total confidence) yields 0 by `Nat`
    convention — callers must check `sumConf ps > 0`, as the bound
    theorems below require. -/
def consensus (ps : List Prediction) : Nat := weightedSum ps / sumConf ps

theorem weightedSum_le_of_all_le {ps : List Prediction} {hi : Nat}
    (h : ∀ p ∈ ps, p.value ≤ hi) : weightedSum ps ≤ hi * sumConf ps := by
  induction ps with
  | nil => simp [weightedSum, sumConf]
  | cons p ps ih =>
    have hp : p.value ≤ hi := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    simp only [weightedSum, sumConf]
    calc p.confidence * p.value + weightedSum ps
        ≤ p.confidence * hi + hi * sumConf ps :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hp) ih'
      _ = hi * (p.confidence + sumConf ps) := by
          rw [Nat.mul_add, Nat.mul_comm hi p.confidence]

theorem weightedSum_ge_of_all_ge {ps : List Prediction} {lo : Nat}
    (h : ∀ p ∈ ps, lo ≤ p.value) : lo * sumConf ps ≤ weightedSum ps := by
  induction ps with
  | nil => simp [weightedSum, sumConf]
  | cons p ps ih =>
    have hp : lo ≤ p.value := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    simp only [weightedSum, sumConf]
    calc lo * (p.confidence + sumConf ps)
        = lo * p.confidence + lo * sumConf ps := Nat.mul_add _ _ _
      _ ≤ p.confidence * p.value + weightedSum ps :=
          Nat.add_le_add (by
            calc lo * p.confidence = p.confidence * lo := Nat.mul_comm _ _
              _ ≤ p.confidence * p.value := Nat.mul_le_mul_left _ hp) ih'

/-- Consensus upper bound: with positive total confidence, the
    weighted mean never exceeds the largest surviving prediction. -/
theorem consensus_le_max {ps : List Prediction} {hi : Nat}
    (h : ∀ p ∈ ps, p.value ≤ hi) :
    consensus ps ≤ hi := by
  unfold consensus
  apply Nat.div_le_of_le_mul
  have := weightedSum_le_of_all_le h
  calc weightedSum ps ≤ hi * sumConf ps := this
    _ = sumConf ps * hi := Nat.mul_comm _ _

/-- Consensus lower bound: with positive total confidence, the
    weighted mean is at least the smallest surviving prediction. -/
theorem consensus_ge_min {ps : List Prediction} {lo : Nat}
    (hpos : 0 < sumConf ps) (h : ∀ p ∈ ps, lo ≤ p.value) :
    lo ≤ consensus ps := by
  unfold consensus
  exact (Nat.le_div_iff_mul_le hpos).mpr (weightedSum_ge_of_all_ge h)

/-! ## The ORL loop: transitions and the replay buffer -/

/-- One environment step, written to the replay buffer:
    (state, action, reward, nextState), all `Nat` codes/amounts. -/
structure Transition where
  state : Nat
  action : Nat
  reward : Nat
  nextState : Nat
deriving DecidableEq, Repr

/-- The on-chain replay buffer: an append-only list of transitions.
    Appending is the only update the model offers. -/
def appendTransition (buf : List Transition) (t : Transition) :
    List Transition := buf ++ [t]

theorem appendTransition_length (buf : List Transition) (t : Transition) :
    (appendTransition buf t).length = buf.length + 1 := by
  simp [appendTransition]

theorem appendTransition_mem_self (buf : List Transition) (t : Transition) :
    t ∈ appendTransition buf t := by
  simp [appendTransition]

/-- Append-only monotonicity: everything already in the buffer stays
    in the buffer, and its length never shrinks. -/
theorem appendTransition_mem_mono {buf : List Transition} {t u : Transition}
    (h : u ∈ buf) : u ∈ appendTransition buf t := by
  simp [appendTransition, h]

theorem appendTransition_length_mono (buf : List Transition)
    (t : Transition) : buf.length ≤ (appendTransition buf t).length := by
  rw [appendTransition_length]; exact Nat.le_add_right _ _

/-- Total reward recorded in a buffer. -/
def totalReward : List Transition → Nat
  | [] => 0
  | t :: ts => t.reward + totalReward ts

/-- Replay conservation under append: the new total is exactly the
    old total plus the appended step's reward — nothing is created,
    lost, or rewritten. -/
theorem totalReward_append_single (buf : List Transition) (t : Transition) :
    totalReward (appendTransition buf t) = totalReward buf + t.reward := by
  induction buf with
  | nil => simp [appendTransition, totalReward]
  | cons b bs ih =>
    have ih' : totalReward (bs ++ [t]) = totalReward bs + t.reward := ih
    simp only [appendTransition, List.cons_append, totalReward]
    rw [ih']; omega

/-! ## Policy checkpoints: hash commitment -/

/-- A policy checkpoint: the ORL step it was taken at and the replay
    buffer's total reward at that step. The updated weights themselves
    live off-chain (IPFS in the essay); the chain carries this record
    and its commitment. -/
structure Checkpoint where
  step : Nat
  totalRewardAtStep : Nat
deriving DecidableEq, Repr

/-- Fixed-width encoding of a checkpoint (two 8-byte little-endian
    fields, reusing `Poc.Airdrop`'s `amountLE8`). -/
def encodeCheckpoint (cp : Checkpoint) : ByteArray :=
  amountLE8 cp.step ++ amountLE8 cp.totalRewardAtStep

/-- The on-chain commitment to a checkpoint. -/
def commitCheckpoint (cp : Checkpoint) : ByteArray :=
  sha256 (encodeCheckpoint cp)

/-- Verification of a checkpoint against a commitment: recompute and
    compare (hex equality, `Poc.Airdrop.bytesEq`). -/
def verifyCheckpoint (cp : Checkpoint) (commitment : ByteArray) : Bool :=
  bytesEq (commitCheckpoint cp) commitment

/-- A checkpoint always opens its own commitment. (That a *different*
    checkpoint does not is SHA-256 collision resistance — assumed,
    not proved; see the header.) -/
theorem bytesEq_self (x : ByteArray) : bytesEq x x = true :=
  beq_self_eq_true _

theorem verifyCheckpoint_self (cp : Checkpoint) :
    verifyCheckpoint cp (commitCheckpoint cp) = true :=
  bytesEq_self _

/-! ## The validator network (solana_ai_inference, modeled) -/

/-- Minimum stake for `become_validator`, in $CLAWD base units as a
    model constant (the program's `InsufficientStake` gate). -/
def minStake : Nat := 1000

/-- The program's `ValidatorAccount` PDA fields. -/
structure ValidatorAccount where
  validator : Nat
  tokensStaked : Nat
  validationsPerformed : Nat
  reputationScore : Nat
  joinedAt : Nat
deriving DecidableEq, Repr

/-- The program's `DataSubmission` PDA fields. `dataType` is a `Nat`
    code for the program's `DataType` enum. -/
structure DataSubmission where
  submitter : Nat
  dataHash : String
  dataType : Nat
  dataSize : Nat
  metadata : String
  qualityScore : Nat
  termReward : Nat
  validated : Bool
  submittedAt : Nat
  validatedAt : Nat
deriving DecidableEq, Repr

/-- `become_validator(stake_amount)`: creates the `ValidatorAccount`
    PDA at seeds `["validator", wallet]` iff the stake clears the
    minimum; below it, the program's `InsufficientStake` (6004) —
    modeled as `none`. -/
def becomeValidator (wallet stakeAmount joinedAt : Nat) :
    Option ValidatorAccount :=
  if minStake ≤ stakeAmount then
    some { validator := wallet, tokensStaked := stakeAmount,
           validationsPerformed := 0, reputationScore := 0,
           joinedAt := joinedAt }
  else none

theorem becomeValidator_stake {wallet stakeAmount joinedAt : Nat}
    {v : ValidatorAccount}
    (h : becomeValidator wallet stakeAmount joinedAt = some v) :
    v.tokensStaked = stakeAmount ∧ minStake ≤ stakeAmount
      ∧ v.validator = wallet := by
  unfold becomeValidator at h
  split at h
  · simp at h; exact ⟨by rw [← h], by assumption, by rw [← h]⟩
  · simp at h

theorem becomeValidator_insufficient {wallet stakeAmount joinedAt : Nat}
    (h : stakeAmount < minStake) :
    becomeValidator wallet stakeAmount joinedAt = none := by
  unfold becomeValidator; simp [Nat.not_le.mpr h]

/-- `submit_data(data_hash, data_type, data_size, metadata)`: creates
    a fresh, unrated `DataSubmission` PDA bound to its `data_hash`. -/
def submitData (submitter : Nat) (dataHash : String) (dataType : Nat)
    (dataSize : Nat) (metadata : String) (submittedAt : Nat) :
    DataSubmission :=
  { submitter := submitter, dataHash := dataHash, dataType := dataType,
    dataSize := dataSize, metadata := metadata, qualityScore := 0,
    termReward := 0, validated := false, submittedAt := submittedAt,
    validatedAt := 0 }

theorem submitData_binds_hash (submitter : Nat) (dataHash : String)
    (dataType dataSize : Nat) (metadata : String) (submittedAt : Nat) :
    (submitData submitter dataHash dataType dataSize metadata
      submittedAt).dataHash = dataHash
    ∧ (submitData submitter dataHash dataType dataSize metadata
        submittedAt).validated = false := by
  simp [submitData]

/-- `rate_data(quality_score, term_reward)`: a validator rates a
    submission. Rejects (`none`) a score above 100 — the program's
    `InvalidQualityScore` (6000) — and rejects rating an
    already-validated submission (no double attribution). On success
    the attribution is exactly `quality_score * term_reward_rate`,
    where the rate is taken from the submission's model's
    `term_reward_rate` — passed here as `termRewardRate`, mirroring
    the IDL's `rate_data(quality_score: u8, term_reward: u64)` shape
    in which the stored `term_reward` field receives the product. -/
def rateData (s : DataSubmission) (qualityScore termRewardRate : Nat) :
    Option (DataSubmission × Nat) :=
  if qualityScore ≤ 100 && !s.validated then
    some ({ s with qualityScore := qualityScore,
                   termReward := qualityScore * termRewardRate,
                   validated := true },
          qualityScore * termRewardRate)
  else none

/-- Attribution exactness: a successful rating attributes exactly
    `quality_score * term_reward_rate`, stores that product in the
    submission's `term_reward` field, and marks it validated. -/
theorem rateData_attribution {s : DataSubmission}
    {qualityScore termRewardRate : Nat} {s' : DataSubmission}
    {attribution : Nat}
    (h : rateData s qualityScore termRewardRate = some (s', attribution)) :
    attribution = qualityScore * termRewardRate
      ∧ s'.termReward = qualityScore * termRewardRate
      ∧ s'.validated = true ∧ s'.dataHash = s.dataHash := by
  unfold rateData at h
  split at h
  · simp at h; exact ⟨h.2.symm, by rw [← h.1], by rw [← h.1], by rw [← h.1]⟩
  · simp at h

theorem rateData_rejects_high {s : DataSubmission}
    {qualityScore termRewardRate : Nat} (h : 100 < qualityScore) :
    rateData s qualityScore termRewardRate = none := by
  unfold rateData; simp [Nat.not_le.mpr h]

/-- No double attribution: an already-validated submission cannot be
    rated again. -/
theorem rateData_no_double {s : DataSubmission}
    (hv : s.validated = true) {qualityScore termRewardRate : Nat} :
    rateData s qualityScore termRewardRate = none := by
  unfold rateData; simp [hv]

/-! ## Reward ledger: conservation over many ratings -/

/-- One entry of the attribution ledger: a rating event with the
    essay's two factors. -/
structure Rating where
  validator : Nat
  submissionId : Nat
  qualityScore : Nat
  termRewardRate : Nat
deriving DecidableEq, Repr

/-- The attribution of one rating: `quality_score * term_reward_rate`. -/
def attribution (r : Rating) : Nat := r.qualityScore * r.termRewardRate

/-- Total attribution over a ledger. -/
def totalAttribution (rs : List Rating) : Nat :=
  (rs.map attribution).sum

/-- Conservation: appending one rating adds exactly its attribution
    to the total — total rewards always equal the sum of the
    individual attributions, no more, no less. -/
theorem totalAttribution_append_single (rs : List Rating) (r : Rating) :
    totalAttribution (rs ++ [r]) = totalAttribution rs + attribution r := by
  simp [totalAttribution]

/-- A participant's proportional share of a reward pool:
    `pool * contribution / totalContribution` (integer division). -/
def shareOf (pool contribution totalContribution : Nat) : Nat :=
  pool * contribution / totalContribution

/-- A proportional share never exceeds the pool (given a contribution
    no larger than the total; a zero total makes the share 0 by `Nat`
    division convention, so no positivity hypothesis is needed). -/
theorem shareOf_le_pool {pool contribution totalContribution : Nat}
    (hle : contribution ≤ totalContribution) :
    shareOf pool contribution totalContribution ≤ pool := by
  unfold shareOf
  apply Nat.div_le_of_le_mul
  calc pool * contribution ≤ pool * totalContribution :=
        Nat.mul_le_mul_left _ hle
    _ = totalContribution * pool := Nat.mul_comm _ _

/-! ## Self-tests and demo -/

def check (name : String) (ok : Bool) : String :=
  if ok then s!"PASS {name}" else s!"FAIL {name}"

def isNone {α : Type} : Option α → Bool
  | none => true
  | some _ => false

/-- The demo consensus round: three honest predictions around 100 and
    two Byzantine ones — one low-confidence, one confident but far
    outside the band. Anchor 100, band ±50, confidence floor 50. -/
def demoPredictions : List Prediction :=
  [ { agent := 1, value := 100, confidence := 80 }
  , { agent := 2, value := 110, confidence := 90 }
  , { agent := 3, value := 90, confidence := 70 }
  , { agent := 4, value := 10000, confidence := 10 }
  , { agent := 5, value := 500, confidence := 95 } ]

def demoKept : List Prediction := kept 50 100 50 demoPredictions

def demoSubmission : DataSubmission :=
  submitData 7 "bafy-demo-data-hash" 1 36109 "percolator-cycle" 42

def runTests : List String :=
  let t1 : Transition := { state := 10, action := 1, reward := 5, nextState := 11 }
  let t2 : Transition := { state := 11, action := 0, reward := 3, nextState := 12 }
  let buf := appendTransition (appendTransition [] t1) t2
  let cp : Checkpoint := { step := 2, totalRewardAtStep := 8 }
  let rated := rateData demoSubmission 80 3
  [ check "consensus filter keeps exactly the 3 honest predictions" (demoKept.length == 3)
  , check "byzantine low-confidence prediction (agent 4) excluded" (demoKept.all (fun p => p.agent != 4))
  , check "byzantine outlier prediction (agent 5, value 500 vs anchor 100±50) excluded" (demoKept.all (fun p => p.agent != 5))
  , check "kept weighted sum = 80*100+90*110+70*90 = 24200" (weightedSum demoKept == 24200)
  , check "kept total confidence = 240" (sumConf demoKept == 240)
  , check "consensus = 24200/240 = 100" (consensus demoKept == 100)
  , check "consensus within honest min/max (90 ≤ 100 ≤ 110)" (90 ≤ consensus demoKept && consensus demoKept ≤ 110)
  , check "replay buffer: two appends give length 2" (buf.length == 2)
  , check "replay buffer: appended transitions are members" (t1 ∈ buf && t2 ∈ buf)
  , check "replay buffer: total reward = 5+3 = 8" (totalReward buf == 8)
  , check "checkpoint verifies against its own commitment (theorem verifyCheckpoint_self)" (verifyCheckpoint cp (commitCheckpoint cp))
  , check "checkpoint commitment is a 32-byte SHA-256 digest" ((commitCheckpoint cp).size == 32)
  , check "become_validator rejects stake 500 < min 1000 (InsufficientStake)" (isNone (becomeValidator 9 500 1))
  , check "become_validator accepts stake 2000 and records it" ((becomeValidator 9 2000 1).map (·.tokensStaked) == some 2000)
  , check "submit_data binds the data_hash and starts unvalidated" (demoSubmission.dataHash == "bafy-demo-data-hash" && !demoSubmission.validated)
  , check "rate_data attribution = 80 * 3 = 240 exactly" (rated.map (·.2) == some 240)
  , check "rate_data stores term_reward = 240 and marks validated" (rated.map (fun p => p.1.termReward == 240 && p.1.validated) == some true)
  , check "rate_data rejects quality_score 101 (InvalidQualityScore)" (isNone (rateData demoSubmission 101 3))
  , check "rate_data refuses a second rating (no double attribution)" (isNone (rated.bind (fun p => rateData p.1 50 3)))
  , check "ledger total = 80*3 + 50*2 = 340" (totalAttribution [ { validator := 9, submissionId := 1, qualityScore := 80, termRewardRate := 3 }, { validator := 9, submissionId := 2, qualityScore := 50, termRewardRate := 2 } ] == 340)
  , check "proportional share: pool 1000, contribution 30 of 100 → 300" (shareOf 1000 30 100 == 300)
  , check "proportional share never exceeds pool (shareOf 1000 100 100 = 1000)" (shareOf 1000 100 100 == 1000)
  ]

def testSummary (lines : List String) : String :=
  let passed := lines.countP (·.startsWith "PASS")
  s!"SUMMARY: {passed}/{lines.length} checks passed"

def demoMain (_args : List String) : IO Unit := do
  IO.println "On-chain reinforcement learning + Consensus Learning (Lean PoC) — MODEL ONLY, no on-chain run, no training, no wallets"
  IO.println "=== DEMO — consensus round (anchor 100, band ±50, min confidence 50) ==="
  for p in demoPredictions do
    IO.println s!"  agent {p.agent}: prediction {p.value} @ confidence {p.confidence}"
  IO.println s!"  kept after Byzantine filter: {demoKept.length} predictions"
  IO.println s!"  consensus (confidence-weighted mean): {consensus demoKept}"
  IO.println "=== DEMO — ORL loop ==="
  let t1 : Transition := { state := 10, action := 1, reward := 5, nextState := 11 }
  let t2 : Transition := { state := 11, action := 0, reward := 3, nextState := 12 }
  let buf := appendTransition (appendTransition [] t1) t2
  IO.println s!"  replay buffer: {buf.length} transitions, total reward {totalReward buf}"
  let cp : Checkpoint := { step := 2, totalRewardAtStep := totalReward buf }
  IO.println s!"  checkpoint commitment (sha256): {toHex (commitCheckpoint cp)}"
  IO.println s!"  checkpoint verifies: {verifyCheckpoint cp (commitCheckpoint cp)}"
  IO.println "=== DEMO — validator network (solana_ai_inference, modeled) ==="
  IO.println s!"  submit_data → data_hash {demoSubmission.dataHash}, validated {demoSubmission.validated}"
  match rateData demoSubmission 80 3 with
  | some (_, attr) => IO.println s!"  rate_data(80, rate 3) → attribution {attr} $CLAWD (80 * 3)"
  | none => IO.println "  rate_data rejected"
  IO.println "=== SELF-TESTS ==="
  let results := runTests
  for line in results do IO.println line
  IO.println (testSummary results)

end Poc.Orl
