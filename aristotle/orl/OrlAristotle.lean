/-! # OrlAristotle.lean — Aristotle proof-API trial file (PREP ONLY)

    Self-contained Lean 4 file carrying the ORL + Consensus Learning
    model from `Poc/Orl.lean` (lean-solana-client, branch
    `poc-attestations`) with its six hardest theorems stated with
    `sorry` for Aristotle's proof search to attempt.

    PROVENANCE / HONESTY:
    - Every definition below is a verbatim copy of the shipped
      model: the SHA-256 block is `Poc/Airdrop.lean`'s portable
      implementation; the rest is `Poc/Orl.lean`'s model (types,
      consensus filter and weighted mean, replay buffer, checkpoint
      commitment, validator-network model, reward ledger), extracted
      mechanically and re-checked by elaborating this file.
      Non-target theorems are omitted from this trial file; the six
      targets are restated at the end.
    - In the shipped module, ALL six theorems are proved with zero
      `sorry` and zero `native_decide` (kernel-checked by
      `lake build`; the binary runs 22/22 checks). The `sorry`s here
      are deliberate: this file measures whether Aristotle can
      RE-DERIVE the proofs, which is the established trial shape for
      the proof API (see `aristotle/darkpool/`).
    - This file is NOT part of the build. It lives in
      `aristotle/orl/` and is never imported by the client.
    - Toolchain: Lean v4.36.0 (the client's pin).
    - No submission has been made. See `README.md` in this folder.
-/

/-- Round constants K. -/
def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
  0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
  0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
  0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
  0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
  0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

/-- Initial hash state H₀. -/
def shaH0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19 ]

/-- Bounds-tolerant `UInt32` array read (0 outside the array). -/
def getU32 (a : Array UInt32) (i : Nat) : UInt32 := (a[i]?).getD 0

/-- Bounds-tolerant `UInt8` array read (0 outside the array). -/
def getU8 (a : Array UInt8) (i : Nat) : UInt8 := (a[i]?).getD 0

/-- Rotate-right on 32-bit words. -/
def rotr32 (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- FIPS 180-4 padding: `0x80`, zeros up to length ≡ 56 (mod 64), then the
    message bit-length as a 64-bit big-endian integer. -/
def shaPad (data : ByteArray) : Array UInt8 :=
  let bitLen : Nat := data.size * 8
  let rem : Nat := (data.size + 1) % 64
  let zeros : Nat := if rem ≤ 56 then 56 - rem else 56 + 64 - rem
  let lenBytes : List UInt8 :=
    (List.range 8).map fun i => ((bitLen / 256 ^ (7 - i)) % 256).toUInt8
  (data.data.toList ++ [0x80] ++ List.replicate zeros 0 ++ lenBytes).toArray

/-- One SHA-256 compression over a 64-byte block. -/
def shaCompress (h : Array UInt32) (block : Array UInt8) : Array UInt32 :=
  -- Message schedule, first 16 words straight from the block (big-endian).
  let w0 : Array UInt32 := (List.range 16).foldl (fun acc i =>
    acc.push (((getU8 block (4 * i)).toUInt32 <<< 24)
      ||| ((getU8 block (4 * i + 1)).toUInt32 <<< 16)
      ||| ((getU8 block (4 * i + 2)).toUInt32 <<< 8)
      ||| (getU8 block (4 * i + 3)).toUInt32)) #[]
  -- Message schedule, remaining 48 words.
  let w : Array UInt32 := (List.range' 16 48).foldl (fun acc i =>
    let s0 : UInt32 := rotr32 (getU32 acc (i - 15)) 7
      ^^^ rotr32 (getU32 acc (i - 15)) 18 ^^^ (getU32 acc (i - 15) >>> 3)
    let s1 : UInt32 := rotr32 (getU32 acc (i - 2)) 17
      ^^^ rotr32 (getU32 acc (i - 2)) 19 ^^^ (getU32 acc (i - 2) >>> 10)
    acc.push (getU32 acc (i - 16) + s0 + getU32 acc (i - 7) + s1)) w0
  -- 64 rounds over the working variables. `ch` is written in the
  -- complement-free form `g ⊕ (e ∧ (f ⊕ g))`, equal to `(e∧f) ⊕ (¬e∧g)`.
  let work : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
    (List.range 64).foldl (fun s t =>
      let (a, b, c, d, e, f, g, hh) := s
      let s1 : UInt32 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch : UInt32 := g ^^^ (e &&& (f ^^^ g))
      let t1 : UInt32 := hh + s1 + ch + getU32 shaK t + getU32 w t
      let s0 : UInt32 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj : UInt32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 : UInt32 := s0 + maj
      (t1 + t2, a, b, c, d + t1, e, f, g))
      (getU32 h 0, getU32 h 1, getU32 h 2, getU32 h 3,
       getU32 h 4, getU32 h 5, getU32 h 6, getU32 h 7)
  let (a, b, c, d, e, f, g, hh) := work
  #[getU32 h 0 + a, getU32 h 1 + b, getU32 h 2 + c, getU32 h 3 + d,
    getU32 h 4 + e, getU32 h 5 + f, getU32 h 6 + g, getU32 h 7 + hh]

/-- A 32-bit word as 4 big-endian bytes. -/
def wordBytesBE (w : UInt32) : ByteArray :=
  ⟨#[(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]⟩

/-- SHA-256 of a byte string, as a 32-byte `ByteArray`. -/
def sha256 (data : ByteArray) : ByteArray :=
  let padded : Array UInt8 := shaPad data
  let blocks : Nat := padded.size / 64
  let h : Array UInt32 := (List.range blocks).foldl
    (fun state b => shaCompress state (padded.extract (b * 64) (b * 64 + 64)))
    shaH0
  h.foldl (fun acc word => acc ++ wordBytesBE word) ByteArray.empty

/-- Lowercase hex digit for a nibble value 0–15. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n + 87)

/-- Lowercase hex encoding of a byte string. -/
def toHex (ba : ByteArray) : String :=
  ba.data.foldl (fun acc b =>
    acc ++ String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]) ""

/-- Byte-string equality via hex (avoids relying on a `BEq ByteArray`). -/
def bytesEq (a b : ByteArray) : Bool := toHex a == toHex b


/-- Amount as 8 little-endian bytes. -/
def amountLE8 (n : Nat) : ByteArray :=
  ⟨((List.range 8).map fun i => ((n / 256 ^ i) % 256).toUInt8).toArray⟩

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

/-- Total reward recorded in a buffer. -/
def totalReward : List Transition → Nat
  | [] => 0
  | t :: ts => t.reward + totalReward ts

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

/-- `submit_data(data_hash, data_type, data_size, metadata)`: creates
    a fresh, unrated `DataSubmission` PDA bound to its `data_hash`. -/
def submitData (submitter : Nat) (dataHash : String) (dataType : Nat)
    (dataSize : Nat) (metadata : String) (submittedAt : Nat) :
    DataSubmission :=
  { submitter := submitter, dataHash := dataHash, dataType := dataType,
    dataSize := dataSize, metadata := metadata, qualityScore := 0,
    termReward := 0, validated := false, submittedAt := submittedAt,
    validatedAt := 0 }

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

/-- A participant's proportional share of a reward pool:
    `pool * contribution / totalContribution` (integer division). -/
def shareOf (pool contribution totalContribution : Nat) : Nat :=
  pool * contribution / totalContribution


/-! ## Trial targets — proved in `Poc/Orl.lean`; `sorry` here. -/

/-- Filter soundness: every survivor clears the confidence floor and
    lies within the deviation band of the anchor. This is the exact
    sense in which outliers and low-confidence (Byzantine) submissions
    are excluded. -/
theorem kept_sound {minConf anchor maxDev : Nat} {ps : List Prediction}
    {p : Prediction} (h : p ∈ kept minConf anchor maxDev ps) :
    minConf ≤ p.confidence ∧ p.value ≤ anchor + maxDev
      ∧ anchor ≤ p.value + maxDev := sorry

theorem weightedSum_le_of_all_le {ps : List Prediction} {hi : Nat}
    (h : ∀ p ∈ ps, p.value ≤ hi) : weightedSum ps ≤ hi * sumConf ps := sorry

theorem weightedSum_ge_of_all_ge {ps : List Prediction} {lo : Nat}
    (h : ∀ p ∈ ps, lo ≤ p.value) : lo * sumConf ps ≤ weightedSum ps := sorry

/-- Replay conservation under append: the new total is exactly the
    old total plus the appended step's reward — nothing is created,
    lost, or rewritten. -/
theorem totalReward_append_single (buf : List Transition) (t : Transition) :
    totalReward (appendTransition buf t) = totalReward buf + t.reward := sorry

/-- Attribution exactness: a successful rating attributes exactly
    `quality_score * term_reward_rate`, stores that product in the
    submission's `term_reward` field, and marks it validated. -/
theorem rateData_attribution {s : DataSubmission}
    {qualityScore termRewardRate : Nat} {s' : DataSubmission}
    {attribution : Nat}
    (h : rateData s qualityScore termRewardRate = some (s', attribution)) :
    attribution = qualityScore * termRewardRate
      ∧ s'.termReward = qualityScore * termRewardRate
      ∧ s'.validated = true ∧ s'.dataHash = s.dataHash := sorry

/-- Conservation: appending one rating adds exactly its attribution
    to the total — total rewards always equal the sum of the
    individual attributions, no more, no less. -/
theorem totalAttribution_append_single (rs : List Rating) (r : Rating) :
    totalAttribution (rs ++ [r]) = totalAttribution rs + attribution r := sorry
