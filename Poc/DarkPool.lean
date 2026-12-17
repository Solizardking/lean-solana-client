import Poc.Airdrop

/-!
# Poc.DarkPool — commit–reveal dark pool with price-time priority matching

A pure-Lean 4 model of the dev's Dark Pool design
(`github.com/Solizardking/Dark-Pool-main`), built the way the other PoCs
in this repo are built: one market, `Nat` arithmetic, the design's own
rules as executable functions, and the design's honesty claims as
kernel-checked theorems (the flagship ones live in this file; companion
invariants in `proofs/DarkPoolInvariants.lean`).

## The design being modeled (from Dark-Pool-main, read 2026-11-29)

* **Commit.** A trader hashes their order and calls `CommitOnly` /
  `DepositAndCommit` on the Solana program (`contracts/src/lib.rs`,
  program `5ak4NJ9GqetoLamWCdeH3gXPHUe6DXQBkazf4arxF1uZ`). The chain
  stores only `(user, orderHash, timestamp, settledAmount, status)` in a
  PDA seeded `["commitment", order_id]` — never the trade details.
  In the original the hash is two-stage Poseidon:
  `h1 = Poseidon5(orderId, user, sellToken, buyToken, sellAmount)`,
  `orderHash = Poseidon3(h1, minBuyAmount, expiresAt)`
  (see `circuits/settlementMatch.circom`).
* **Reveal to the matcher.** Order details go off-chain to the Warlock
  matching engine (Go), which matches with **price-time priority**
  (bids: price DESC, then arrival ASC; asks: price ASC, then arrival
  ASC), supports partial fills, and executes at the average of the two
  limit prices clamped into both orders' variance bands
  (`warlock/internal/matcher/`).
* **Prove.** The Engine generates a Groth16 proof over the
  `SettlementMatch` circuit, which attests: both Poseidon commitments
  match the on-chain hashes; tokens cross-match; neither order is
  expired; fills do not overfill (`fill + settledSoFar ≤ sellAmount`);
  and both sides get at least their committed proportional rate
  (`counterFill · sellAmount ≥ fill · minBuyAmount`, both directions).
* **Settle.** The engine authority calls `ProveAndSettle` /
  `MarkFullySettled` on the program, which tracks `settled_amount`
  per commitment. (Stated in the program's own comments: the SVM
  program does **not** run the BN128 pairing on-chain — "engine
  authority is the gate" — the proof bytes are carried with the call.)
* **TEE receipts.** Dark Pool's WD-TEE adapter
  (`app/wd-tee-gateway`) issues a receipt for every private message,
  stamped with a receipt id, an attestation-report hash, and — when
  anchored — a link to a clawd-tee `TeeProofV2` PDA on Solana.
  clawd-tee (`github.com/Solizardking/clawd-tee`) is the replaceable
  confidential provider: a TEE-bound inference/attestation gateway
  whose proofs anchor on-chain. In Dark Pool it is the attestation
  authority for the off-chain path; the desk itself is paper/devnet
  first.

## What this model does — and the substitutions, stated plainly

* One market (base/quote). An order is the circuit's order:
  `(id, user, side, sellAmount, minBuyAmount, expiresAt)` plus the
  matcher's bookkeeping (arrival `seq`, settled counters). `side`
  encodes the token orientation: a **sell** sells `sellAmt` base and
  demands at least `minBuy` quote in total; a **buy** sells `sellAmt`
  quote (its budget) and demands at least `minBuy` base in total. The
  implied limit rate (quote per base) is `minBuy/sellAmt` for a sell
  and `sellAmt/minBuy` for a buy.
* **Hash substitution:** commitments here are
  `sha256(encode(order, salt))` using this repo's own portable SHA-256
  (imported from `Poc.Airdrop`) — **not** Poseidon. The commitment
  plays the same role (hiding + binding); the field-fixing theorem
  below is proved for the field preimage and composed with SHA-256
  collision resistance, which is an *assumption*, labelled as such —
  the same kind of assumption the production Poseidon commitment
  rests on.
* **Execution price:** the Warlock engine averages the two limit
  prices; this model's engine executes at the *resting (maker)
  order's* limit rate, rounding the quote leg in the maker's favour.
  That is a different, simpler engine policy — and it does not matter
  for settlement soundness, because settlement here re-verifies the
  circuit's exact proportional inequalities for every proposed fill
  and rejects fills that fail them (rounding dust genuinely causes
  rejections; the test suite exhibits one). Engine proposes, verifier
  disposes — the same split as Warlock/Engine/program in the original.
* **ZK:** no Groth16 circuit is reproduced, and nothing here is a ZK
  proof. The Lean theorems play the *verifier's* role at the model
  level: they prove the matching/settlement rules themselves never
  violate the properties the circuit attests per-match.
* **TEE:** the matcher boundary is modeled by state separation — the
  book of revealed orders is private state, the chain sees only
  `Commitment` records (hash, settled amount, status). Settlement
  appends a `Receipt` record whose `batchHash` is a plain SHA-256
  digest of the settlement record, playing the receipt's *linking*
  role. **No TEE attestation is generated or verified by this code**;
  in the real system that is clawd-tee's job, off-chain.
* **Solana:** no on-chain run. `State` models the program's accounts
  (commitments, vault escrow, balances) as data; nothing is signed
  or submitted.

## PROVEN (theorems in this file, checked by `lake build`, no `sorry`)

* `settle_conservation_base` / `settle_conservation_quote` — a verified
  settlement never creates or destroys base or quote: free balances +
  vault escrow are exactly preserved (refunds of unspent escrow on
  completion included).
* `settle_filled_le` — after any settlement, both orders' settled
  sell amounts are `≤` their committed sell amounts (no overfill).
* `settle_opens` — settlement only succeeds when both reveals open
  the on-chain commitments (the exact byte-equality check the code
  performs) and both commitments are active and unexpired.
* `matchList_no_skip` — **price-time priority**: given the candidate
  list in priority order, if a later candidate receives a fill while
  an earlier candidate was crossing, unexpired and had quantity left,
  then the earlier candidate was filled to exhaustion first.
* `preimage_inj` — the commitment preimage is injective in the order
  fields: a reveal that opens a commitment fixes id, user, side,
  sell amount, min-buy amount and expiry (composed with SHA-256
  collision resistance — assumed, see above).

Companion file `proofs/DarkPoolInvariants.lean` adds: commit/cancel
conservation, end-to-end `submitOrder` conservation, the candidate
sort's permutation + sortedness theorems with the price-time
composition, and commitment-hash stability under settlement.
-/

namespace Poc.DarkPool

/-- Side of an order in the single modeled market. A `sell` offers
    base and wants quote; a `buy` offers quote (its budget) and wants
    base. This is the token orientation of the circuit's
    `(sellToken, buyToken)` pair, specialised to one market. -/
inductive Side where
  | buy
  | sell
deriving DecidableEq, Repr

def sideCode : Side → Nat
  | .buy => 0
  | .sell => 1

def sideByte : Side → UInt8
  | .buy => 0
  | .sell => 1

theorem sideCode_inj {a b : Side} (h : sideCode a = sideCode b) : a = b := by
  cases a <;> cases b <;> simp [sideCode] at h ⊢

/-- A revealed order — the private data the matcher (inside the TEE
    boundary) sees. The chain never sees this; it sees only
    `commitOf order salt` (see `Commitment`).

    Field meanings follow the SettlementMatch circuit: the order sells
    `sellAmt` of its sell token and demands at least `minBuy` of its
    buy token in total. `filledSell` / `filledBuy` are the settled
    counters (the on-chain commitment tracks `filledSell` as its
    `settled_amount`). -/
structure Order where
  id : Nat
  user : Nat
  side : Side
  sellAmt : Nat
  minBuy : Nat
  expiresAt : Nat
  seq : Nat
  filledSell : Nat := 0
  filledBuy : Nat := 0
deriving DecidableEq, Repr

/-- An order is well-formed when both committed amounts are positive
    (the original validates positive quantities; a zero denominator
    would also make the rate meaningless). -/
def valid (o : Order) : Bool :=
  0 < o.sellAmt && 0 < o.minBuy

/-- Sell-token amount not yet settled (what the vault still escrows
    for this order, before completion close-out). -/
def remainingSell (o : Order) : Nat :=
  o.sellAmt - o.filledSell

/-- Base-token amount still wanted/offered: for a sell, the base not
    yet sold; for a buy, the base not yet received. Matching works in
    base units, as Warlock does. -/
def remainingBase (o : Order) : Nat :=
  match o.side with
  | .sell => o.sellAmt - o.filledSell
  | .buy => o.minBuy - o.filledBuy

/-- An order can be matched when it is well-formed, unexpired, and
    has both sell-token escrow and base quantity remaining. -/
def active (o : Order) (now : Nat) : Bool :=
  valid o && now < o.expiresAt && 0 < remainingSell o && 0 < remainingBase o

/-- The order's limit rate (quote per base) as a numerator/denominator
    pair, kept un-divided so all comparisons are exact cross-products:
    sell → `minBuy / sellAmt`; buy → `sellAmt / minBuy`. -/
def rateNum (o : Order) : Nat :=
  match o.side with
  | .sell => o.minBuy
  | .buy => o.sellAmt

def rateDen (o : Order) : Nat :=
  match o.side with
  | .sell => o.sellAmt
  | .buy => o.minBuy

/-- Warlock's crossing rule, in the circuit's proportional form: a
    sell and a buy cross iff the buyer's ceiling rate is at least the
    seller's floor rate, `sell.minBuy · buy.minBuy ≤ buy.sellAmt ·
    sell.sellAmt` (cross-multiplied, exact). -/
def crosses (s b : Order) : Bool :=
  s.minBuy * b.minBuy ≤ b.sellAmt * s.sellAmt

/-- Crossing between two orders of opposite sides, either orientation. -/
def crossesPair (a b : Order) : Bool :=
  match a.side, b.side with
  | .sell, .buy => crosses a b
  | .buy, .sell => crosses b a
  | _, _ => false

/-- Unpack an `active` order: all four conjuncts as propositions. -/
theorem active_facts {o : Order} {now : Nat} (h : active o now = true) :
    valid o = true ∧ now < o.expiresAt ∧ 0 < remainingSell o ∧
    0 < remainingBase o := by
  have h2 : (valid o && decide (now < o.expiresAt) &&
      decide (0 < remainingSell o) && decide (0 < remainingBase o)) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h2
  exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

/-! ## Commitments -/

/-- The committed fields of an order, as a `Nat` list — the preimage
    whose injectivity is proved below (`preimage_inj`). The byte
    encoding used for hashing renders exactly these fields at fixed
    widths, in this order, followed by the salt. -/
def orderFields (o : Order) : List Nat :=
  [o.id, o.user, sideCode o.side, o.sellAmt, o.minBuy, o.expiresAt]

/-- The full commitment preimage: fields ++ salt bytes. -/
def preimage (o : Order) (salt : ByteArray) : List Nat :=
  orderFields o ++ salt.data.toList.map (·.toNat)

/-- 8 little-endian bytes of a `Nat` (value mod 2^64), the fixed-width
    field rendering used by the byte encoding. -/
def le64 (n : Nat) : ByteArray :=
  ⟨((List.range 8).map (fun i => UInt8.ofNat ((n >>> (8 * i)) % 256))).toArray⟩

/-- Canonical byte encoding of an order + salt: five LE64 fields, one
    side byte, one LE64 (expiry), then the raw salt. Every field has a
    fixed width, so the encoding is a rendering of `preimage`. -/
def encodeOrder (o : Order) (salt : ByteArray) : ByteArray :=
  le64 o.id ++ le64 o.user ++ ⟨#[sideByte o.side]⟩ ++ le64 o.sellAmt ++
    le64 o.minBuy ++ le64 o.expiresAt ++ salt

/-- The commitment: SHA-256 of the encoding, using this repo's own
    portable SHA-256 (from `Poc.Airdrop`). The production design uses
    Poseidon (ZK-circuit-friendly); the substitution is stated in the
    header — the commitment's role (hiding + binding) is the same. -/
def commitOf (o : Order) (salt : ByteArray) : ByteArray :=
  sha256 (encodeOrder o salt)

/-- **Theorem (commitment fixes the fields).** If two order/salt pairs
    have the same preimage, then every committed field is equal —
    id, user, side, sell amount, min-buy amount, expiry — and the salt
    bytes are equal. Composed with the fixed-width rendering and
    SHA-256 collision resistance (an assumption, not proved here),
    this is the model-level statement that a reveal opening a
    commitment fixes side/price/quantity. -/
theorem preimage_inj {o o' : Order} {s s' : ByteArray}
    (h : preimage o s = preimage o' s') :
    o.id = o'.id ∧ o.user = o'.user ∧ o.side = o'.side ∧
    o.sellAmt = o'.sellAmt ∧ o.minBuy = o'.minBuy ∧
    o.expiresAt = o'.expiresAt ∧
    s.data.toList.map (·.toNat) = s'.data.toList.map (·.toNat) := by
  simp only [preimage, orderFields, List.cons_append, List.nil_append,
    List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, sideCode_inj h3, h4, h5, h6, h7⟩

/-! ## Fills and the matching engine (Warlock, modeled) -/

/-- A proposed/executed fill between a sell order and a buy order:
    `baseQty` base moves seller → buyer, `quoteQty` quote moves
    buyer → seller. These are exactly the circuit's public fill
    amounts (`sellerFillAmount` = `baseQty` for the seller,
    `buyerFillAmount` = `quoteQty` for the buyer). -/
structure Fill where
  sellId : Nat
  buyId : Nat
  baseQty : Nat
  quoteQty : Nat
deriving DecidableEq, Repr

/-- Apply a fill to one of its two orders, updating the settled
    counters. (The other order is updated by its own call.) -/
def applyFill (o : Order) (f : Fill) : Order :=
  match o.side with
  | .sell => { o with filledSell := o.filledSell + f.baseQty,
                      filledBuy := o.filledBuy + f.quoteQty }
  | .buy => { o with filledSell := o.filledSell + f.quoteQty,
                     filledBuy := o.filledBuy + f.baseQty }

theorem applyFill_remainingBase (o : Order) (f : Fill) :
    remainingBase (applyFill o f) = remainingBase o - f.baseQty := by
  obtain ⟨id, user, side, sellAmt, minBuy, exp, seq, fs, fb⟩ := o
  cases side <;> simp only [applyFill, remainingBase] <;> rw [Nat.sub_sub]

theorem applyFill_id (o : Order) (f : Fill) : (applyFill o f).id = o.id := by
  obtain ⟨id, user, side, sellAmt, minBuy, exp, seq, fs, fb⟩ := o
  cases side <;> rfl

theorem applyFill_side (o : Order) (f : Fill) :
    (applyFill o f).side = o.side := by
  obtain ⟨id, user, side, sellAmt, minBuy, exp, seq, fs, fb⟩ := o
  cases side <;> rfl

theorem applyFill_rates (o : Order) (f : Fill) :
    (applyFill o f).sellAmt = o.sellAmt ∧ (applyFill o f).minBuy = o.minBuy ∧
    (applyFill o f).expiresAt = o.expiresAt ∧ (applyFill o f).seq = o.seq := by
  obtain ⟨id, user, side, sellAmt, minBuy, exp, seq, fs, fb⟩ := o
  cases side <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The quote leg for a fill of `q` base, executed at the *resting
    (maker) order's* limit rate, rounded in the maker's favour: a
    resting sell gets `ceil(q · minBuy / sellAmt)` (at least its
    floor rate); a resting buy pays `floor(q · sellAmt / minBuy)`
    (at most its ceiling rate). Settlement still re-verifies the
    circuit's exact inequalities — see `verifyFill`. -/
def quoteAt (maker : Order) (q : Nat) : Nat :=
  match maker.side with
  | .sell => (q * maker.minBuy + maker.sellAmt - 1) / maker.sellAmt
  | .buy => q * maker.sellAmt / maker.minBuy

/-- One matching step: incoming order `inc` against one resting
    candidate `c` (the maker). Returns the updated pair and the
    proposed fill, if any. A step happens only when both orders are
    active, on opposite sides, and crossing; the fill quantity is
    `min` of the two base remainings (Warlock's partial-fill rule). -/
def matchStep (now : Nat) (inc c : Order) : Order × Order × Option Fill :=
  if c.side = inc.side then (inc, c, none)
  else if !(active c now && active inc now) then (inc, c, none)
  else if !crossesPair inc c then (inc, c, none)
  else
    let q := min (remainingBase inc) (remainingBase c)
    let qq := quoteAt c q
    let f : Fill := if inc.side = .buy
      then ⟨c.id, inc.id, q, qq⟩ else ⟨inc.id, c.id, q, qq⟩
    (applyFill inc f, applyFill c f, some f)

/-- The matching pass: walk the candidate list **in the order given**
    (the caller supplies it in price-time priority order — Warlock's
    candidate query is `ORDER BY price ASC/DESC, created_at ASC`;
    `sortCands` below produces that order), matching
    the incoming order against each candidate in turn. Returns the
    updated incoming order, the updated candidate list, and the
    proposed fills in the order they were made. -/
def matchList (now : Nat) (inc : Order) : List Order → Order × List Order × List Fill
  | [] => (inc, [], [])
  | c :: cs =>
      let (inc₁, c₁, f) := matchStep now inc c
      let (inc₂, cs₂, fs) := matchList now inc₁ cs
      (inc₂, c₁ :: cs₂, match f with | some f => f :: fs | none => fs)

/-- The fill a successful step proposes: base quantity is the min of
    the two base remainings; the quote leg is at the maker's rate. -/
def matchFill (inc c : Order) : Fill :=
  let q := min (remainingBase inc) (remainingBase c)
  let qq := quoteAt c q
  if inc.side = .buy then ⟨c.id, inc.id, q, qq⟩ else ⟨inc.id, c.id, q, qq⟩

theorem matchFill_baseQty (inc c : Order) :
    (matchFill inc c).baseQty = min (remainingBase inc) (remainingBase c) := by
  unfold matchFill
  cases h : inc.side <;> rfl

theorem matchFill_ids (inc c : Order) :
    ((matchFill inc c).sellId = c.id ∧ (matchFill inc c).buyId = inc.id) ∨
    ((matchFill inc c).sellId = inc.id ∧ (matchFill inc c).buyId = c.id) := by
  unfold matchFill
  cases h : inc.side
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- The fill branch of `matchStep`, as an equation: when the guards
    pass (opposite sides, both active, crossing), the step is exactly
    the min-quantity fill at the maker's rate. -/
theorem matchStep_eq_fill {now : Nat} {inc c : Order}
    (hside : ¬ c.side = inc.side)
    (hactc : active c now = true) (hacti : active inc now = true)
    (hcross : crossesPair inc c = true) :
    matchStep now inc c =
      (applyFill inc (matchFill inc c), applyFill c (matchFill inc c),
        some (matchFill inc c)) := by
  unfold matchStep matchFill
  rw [if_neg hside,
    if_neg (by simp [hactc, hacti] : ¬((!(active c now && active inc now)) = true)),
    if_neg (by simp [hcross] : ¬((!crossesPair inc c) = true))]

theorem matchStep_none_of_side {now : Nat} {inc c : Order}
    (hs : c.side = inc.side) : matchStep now inc c = (inc, c, none) := by
  unfold matchStep
  rw [if_pos hs]

theorem matchStep_none_of_inactive {now : Nat} {inc c : Order}
    (hside : ¬ c.side = inc.side)
    (h : active c now = false ∨ active inc now = false) :
    matchStep now inc c = (inc, c, none) := by
  unfold matchStep
  rw [if_neg hside,
    if_pos (by cases h with | inl h' => simp [h'] | inr h' => simp [h'] :
      ((!(active c now && active inc now)) = true))]

theorem matchStep_none_of_nocross {now : Nat} {inc c : Order}
    (hside : ¬ c.side = inc.side)
    (hactc : active c now = true) (hacti : active inc now = true)
    (hcross : crossesPair inc c = false) :
    matchStep now inc c = (inc, c, none) := by
  unfold matchStep
  rw [if_neg hside,
    if_neg (by simp [hactc, hacti] : ¬((!(active c now && active inc now)) = true)),
    if_pos (by simp [hcross] : ((!crossesPair inc c) = true))]

/-- A successful step is exactly the `matchFill` fill applied to both
    orders. (The guard facts are recovered from the result's shape via
    the three `none` lemmas.) -/
theorem matchStep_some_eq {now : Nat} {inc c inc' c' : Order} {f : Fill}
    (h : matchStep now inc c = (inc', c', some f)) :
    inc' = applyFill inc (matchFill inc c) ∧
    c' = applyFill c (matchFill inc c) ∧ f = matchFill inc c ∧
    active c now = true ∧ active inc now = true ∧
    crossesPair inc c = true := by
  have hside : ¬ c.side = inc.side := by
    intro hs
    rw [matchStep_none_of_side hs] at h
    simp at h
  have hact : active c now = true ∧ active inc now = true := by
    cases ha : active c now
    · rw [matchStep_none_of_inactive hside (Or.inl ha)] at h; simp at h
    · cases hb : active inc now
      · rw [matchStep_none_of_inactive hside (Or.inr hb)] at h; simp at h
      · exact ⟨rfl, rfl⟩
  have hcross : crossesPair inc c = true := by
    cases hc : crossesPair inc c
    · rw [matchStep_none_of_nocross hside hact.1 hact.2 hc] at h; simp at h
    · rfl
  rw [matchStep_eq_fill hside hact.1 hact.2 hcross] at h
  simp only [Prod.mk.injEq, Option.some.injEq] at h
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm, hact.1, hact.2, hcross⟩

/-- **Step spec.** A successful step's fill is positive, bounded by
    both orders' base remainings, and exhausts at least one side;
    both orders keep their identity and committed fields. -/
theorem matchStep_spec {now : Nat} {inc c inc' c' : Order} {f : Fill}
    (h : matchStep now inc c = (inc', c', some f)) :
    0 < f.baseQty ∧ f.baseQty ≤ remainingBase inc ∧
    f.baseQty ≤ remainingBase c ∧
    (remainingBase inc' = 0 ∨ remainingBase c' = 0) ∧
    inc'.id = inc.id ∧ c'.id = c.id ∧
    inc'.sellAmt = inc.sellAmt ∧ inc'.minBuy = inc.minBuy ∧
    inc'.side = inc.side ∧ inc'.seq = inc.seq ∧ inc'.expiresAt = inc.expiresAt ∧
    c'.sellAmt = c.sellAmt ∧ c'.minBuy = c.minBuy ∧
    c'.side = c.side ∧ c'.seq = c.seq ∧ c'.expiresAt = c.expiresAt := by
  obtain ⟨rfl, rfl, rfl, hactc, hacti, -⟩ := matchStep_some_eq h
  have hrem : 0 < remainingBase inc ∧ 0 < remainingBase c :=
    ⟨(active_facts hacti).2.2.2, (active_facts hactc).2.2.2⟩
  have hmin : min (remainingBase inc) (remainingBase c) = remainingBase inc ∨
      min (remainingBase inc) (remainingBase c) = remainingBase c := by
    cases Nat.le_total (remainingBase inc) (remainingBase c) with
    | inl hle => exact Or.inl (Nat.min_eq_left hle)
    | inr hle => exact Or.inr (Nat.min_eq_right hle)
  refine ⟨?_, ?_, ?_, ?_, applyFill_id inc _, applyFill_id c _,
    (applyFill_rates inc _).1, (applyFill_rates inc _).2.1,
    applyFill_side inc _, (applyFill_rates inc _).2.2.2, (applyFill_rates inc _).2.2.1,
    (applyFill_rates c _).1, (applyFill_rates c _).2.1,
    applyFill_side c _, (applyFill_rates c _).2.2.2, (applyFill_rates c _).2.2.1⟩
  · rw [matchFill_baseQty]; omega
  · rw [matchFill_baseQty]; exact Nat.min_le_left _ _
  · rw [matchFill_baseQty]; exact Nat.min_le_right _ _
  · rw [applyFill_remainingBase, applyFill_remainingBase, matchFill_baseQty]
    cases hmin with
    | inl hm => left; omega
    | inr hm => right; omega

/-- A failed step leaves both orders untouched. -/
theorem matchStep_fst_snd_of_none {now : Nat} {inc c i c' : Order}
    (h : matchStep now inc c = (i, c', none)) : i = inc ∧ c' = c := by
  by_cases hs : c.side = inc.side
  · rw [matchStep_none_of_side hs] at h
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.1.symm⟩
  · by_cases ha : active c now = true ∧ active inc now = true
    · by_cases hx : crossesPair inc c = true
      · rw [matchStep_eq_fill hs ha.1 ha.2 hx] at h
        simp at h
      · have hx' : crossesPair inc c = false := by
          cases hcc : crossesPair inc c
          · rfl
          · exact absurd hcc hx
        rw [matchStep_none_of_nocross hs ha.1 ha.2 hx'] at h
        simp only [Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.1.symm⟩
    · have hdis : active c now = false ∨ active inc now = false := by
        cases ha1 : active c now <;> cases ha2 : active inc now <;> simp_all
      rw [matchStep_none_of_inactive hs hdis] at h
      simp only [Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.1.symm⟩

theorem applyFill_remainingSell_le (o : Order) (f : Fill) :
    remainingSell (applyFill o f) ≤ remainingSell o := by
  obtain ⟨id, user, side, sellAmt, minBuy, exp, seq, fs, fb⟩ := o
  cases side <;> simp only [applyFill, remainingSell] <;> omega

/-- Facts about the incoming order after one step, in all cases:
    identity and committed fields are preserved, and both remaining
    quantities only shrink. -/
theorem matchStep_inc_facts {now : Nat} {inc c : Order} :
    ∀ (i : Order) (c' : Order) (f : Option Fill),
    matchStep now inc c = (i, c', f) →
    i.id = inc.id ∧ i.side = inc.side ∧ i.sellAmt = inc.sellAmt ∧
    i.minBuy = inc.minBuy ∧ i.expiresAt = inc.expiresAt ∧ i.seq = inc.seq ∧
    remainingBase i ≤ remainingBase inc ∧
    remainingSell i ≤ remainingSell inc := by
  intro i c' f h
  cases f with
  | none =>
      obtain ⟨rfl, rfl⟩ := matchStep_fst_snd_of_none h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | some f₀ =>
      obtain ⟨rfl, rfl, rfl, -, -, -⟩ := matchStep_some_eq h
      exact ⟨applyFill_id inc _, applyFill_side inc _,
        (applyFill_rates inc _).1, (applyFill_rates inc _).2.1,
        (applyFill_rates inc _).2.2.1, (applyFill_rates inc _).2.2.2,
        by rw [applyFill_remainingBase]; omega,
        applyFill_remainingSell_le inc _⟩

/-- Facts about the candidate order after one step, in all cases. -/
theorem matchStep_cand_facts {now : Nat} {inc c : Order} :
    ∀ (i : Order) (c' : Order) (f : Option Fill),
    matchStep now inc c = (i, c', f) →
    c'.id = c.id ∧ c'.side = c.side ∧ c'.sellAmt = c.sellAmt ∧
    c'.minBuy = c.minBuy ∧ c'.expiresAt = c.expiresAt ∧ c'.seq = c.seq ∧
    remainingBase c' ≤ remainingBase c ∧
    remainingSell c' ≤ remainingSell c := by
  intro i c' f h
  cases f with
  | none =>
      obtain ⟨rfl, rfl⟩ := matchStep_fst_snd_of_none h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | some f₀ =>
      obtain ⟨rfl, rfl, rfl, -, -, -⟩ := matchStep_some_eq h
      exact ⟨applyFill_id c _, applyFill_side c _,
        (applyFill_rates c _).1, (applyFill_rates c _).2.1,
        (applyFill_rates c _).2.2.1, (applyFill_rates c _).2.2.2,
        by rw [applyFill_remainingBase]; omega,
        applyFill_remainingSell_le c _⟩

/-- One unfolding of `matchList` on a cons list. -/
theorem matchList_cons_eq (now : Nat) (inc c : Order) (cs : List Order) :
    matchList now inc (c :: cs) =
      let (inc₁, c₁, f) := matchStep now inc c
      let (inc₂, cs₂, fs) := matchList now inc₁ cs
      (inc₂, c₁ :: cs₂, match f with | some f => f :: fs | none => fs) := rfl

/-- The incoming order's identity/committed fields survive a whole
    matching pass, and its remaining quantities only shrink. -/
theorem matchList_inc_facts {now : Nat} {inc : Order} :
    ∀ (cs : List Order) (inc' : Order) (cs' : List Order) (fs : List Fill),
    matchList now inc cs = (inc', cs', fs) →
    inc'.id = inc.id ∧ inc'.side = inc.side ∧ inc'.sellAmt = inc.sellAmt ∧
    inc'.minBuy = inc.minBuy ∧ inc'.expiresAt = inc.expiresAt ∧
    inc'.seq = inc.seq ∧
    remainingBase inc' ≤ remainingBase inc ∧
    remainingSell inc' ≤ remainingSell inc := by
  intro cs
  induction cs generalizing inc with
  | nil =>
      intro inc' cs' fs h
      simp only [matchList, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | cons c cs ih =>
      intro inc' cs' fs h
      rw [matchList_cons_eq] at h
      simp only [Prod.mk.injEq] at h
      have hstep : matchStep now inc c =
          ((matchStep now inc c).1, (matchStep now inc c).2.1,
            (matchStep now inc c).2.2) := rfl
      have hrec : matchList now (matchStep now inc c).1 cs =
          ((matchList now (matchStep now inc c).1 cs).1,
            (matchList now (matchStep now inc c).1 cs).2.1,
            (matchList now (matchStep now inc c).1 cs).2.2) := rfl
      have hs := matchStep_inc_facts _ _ _ hstep
      have hr := ih _ _ _ hrec
      rw [← h.1]
      exact ⟨hr.1.trans hs.1, hr.2.1.trans hs.2.1, hr.2.2.1.trans hs.2.2.1,
        hr.2.2.2.1.trans hs.2.2.2.1, hr.2.2.2.2.1.trans hs.2.2.2.2.1,
        hr.2.2.2.2.2.1.trans hs.2.2.2.2.2.1,
        Nat.le_trans hr.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.1,
        Nat.le_trans hr.2.2.2.2.2.2.2 hs.2.2.2.2.2.2.2⟩

/-- Every fill a matching pass proposes is positive and bounded by
    the incoming order's initial base remaining. (Each fill is
    additionally bounded by its own candidate's remaining and
    exhausts one side — that is `matchStep_spec` at the step where
    the fill was made.) -/
theorem matchList_fills_bounded {now : Nat} {inc : Order} :
    ∀ (cs : List Order) (inc' : Order) (cs' : List Order) (fs : List Fill),
    matchList now inc cs = (inc', cs', fs) →
    ∀ f ∈ fs, 0 < f.baseQty ∧ f.baseQty ≤ remainingBase inc := by
  intro cs
  induction cs generalizing inc with
  | nil =>
      intro inc' cs' fs h f hf
      simp only [matchList, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp at hf
  | cons c cs ih =>
      intro inc' cs' fs h f hf
      rw [matchList_cons_eq] at h
      simp only [Prod.mk.injEq] at h
      have hstep : matchStep now inc c =
          ((matchStep now inc c).1, (matchStep now inc c).2.1,
            (matchStep now inc c).2.2) := rfl
      have hrec : matchList now (matchStep now inc c).1 cs =
          ((matchList now (matchStep now inc c).1 cs).1,
            (matchList now (matchStep now inc c).1 cs).2.1,
            (matchList now (matchStep now inc c).1 cs).2.2) := rfl
      have hs := matchStep_inc_facts _ _ _ hstep
      have h3 : fs = (match (matchStep now inc c).2.2 with
          | some f₀ => f₀ :: (matchList now (matchStep now inc c).1 cs).2.2
          | none => (matchList now (matchStep now inc c).1 cs).2.2) :=
        h.2.2.symm
      rw [h3] at hf
      cases hfopt : (matchStep now inc c).2.2 with
      | none =>
          simp only [hfopt] at hf
          rw [hfopt] at hstep
          have hr := ih _ _ _ hrec f hf
          have hnone := matchStep_fst_snd_of_none hstep
          rw [hnone.1] at hr
          exact hr
      | some f₀ =>
          simp only [hfopt, List.mem_cons] at hf
          rw [hfopt] at hstep
          cases hf with
          | inl hff =>
              have hspec := matchStep_spec hstep
              rw [hff]
              exact ⟨hspec.1, hspec.2.1⟩
          | inr hf₂ =>
              have hr := ih _ _ _ hrec f hf₂
              exact ⟨hr.1, Nat.le_trans hr.2 hs.2.2.2.2.2.2.1⟩

/-- `crossesPair` depends only on the two orders' sides and committed
    rate fields — all of which matching and settlement preserve. -/
theorem crossesPair_congr {x x' y y' : Order}
    (hx : x'.side = x.side ∧ x'.sellAmt = x.sellAmt ∧ x'.minBuy = x.minBuy)
    (hy : y'.side = y.side ∧ y'.sellAmt = y.sellAmt ∧ y'.minBuy = y.minBuy) :
    crossesPair x' y' = crossesPair x y := by
  unfold crossesPair
  rw [hx.1, hy.1]
  cases x.side <;> cases y.side <;>
    simp only [crosses, hx.2.1, hx.2.2, hy.2.1, hy.2.2]

/-- Why an order is inactive, as a disjunction of concrete facts. -/
theorem active_eq_false_facts {o : Order} {now : Nat}
    (h : active o now = false) :
    valid o = false ∨ ¬ now < o.expiresAt ∨ remainingSell o = 0 ∨
    remainingBase o = 0 := by
  have h2 : (valid o && decide (now < o.expiresAt) &&
      decide (0 < remainingSell o) && decide (0 < remainingBase o)) = false := h
  cases hv : valid o <;> cases hd1 : decide (now < o.expiresAt) <;>
    cases hd2 : decide (0 < remainingSell o) <;>
    cases hd3 : decide (0 < remainingBase o) <;>
    first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl (decide_eq_false_iff_not.mp hd1))
      | exact Or.inr (Or.inr (Or.inl
          (by have h' := decide_eq_false_iff_not.mp hd2; omega)))
      | exact Or.inr (Or.inr (Or.inr
          (by have h' := decide_eq_false_iff_not.mp hd3; omega)))
      | simp_all

/-- **Price-time priority (no-skip).** After a matching pass over a
    candidate list, if the incoming order is still active (in
    particular it still has base quantity left), then NO order left
    in the updated candidate list is both active and crossing it.
    Every candidate was visited in list order; one that could have
    matched either did match (exhausting one side) or was already
    unable to match for a reason that persists to the end of the
    pass: same side, inactivity that fills cannot cure (fields and
    expiry never change; remaining quantities only shrink), or
    non-crossing at committed rates that never change. Since the
    pass visits candidates in the order given — and `sortCands`
    (below) produces price-time order — an earlier/better crossing
    order can never be skipped in favour of a later/worse one. -/
theorem matchList_no_skip {now : Nat} {inc : Order} :
    ∀ (cs : List Order) (inc' : Order) (cs' : List Order) (fs : List Fill),
    matchList now inc cs = (inc', cs', fs) →
    active inc' now = true →
    ∀ c' ∈ cs', c'.side ≠ inc'.side → active c' now = true →
    crossesPair inc' c' = false := by
  intro cs
  induction cs generalizing inc with
  | nil =>
      intro inc' cs' fs h hact c' hc'
      simp only [matchList, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp at hc'
  | cons c cs ih =>
      intro inc' cs' fs h hact c' hc' hside hactc
      rw [matchList_cons_eq] at h
      simp only [Prod.mk.injEq] at h
      have hstep : matchStep now inc c =
          ((matchStep now inc c).1, (matchStep now inc c).2.1,
            (matchStep now inc c).2.2) := rfl
      have hrec : matchList now (matchStep now inc c).1 cs =
          ((matchList now (matchStep now inc c).1 cs).1,
            (matchList now (matchStep now inc c).1 cs).2.1,
            (matchList now (matchStep now inc c).1 cs).2.2) := rfl
      have hs := matchStep_inc_facts _ _ _ hstep
      have hc := matchStep_cand_facts _ _ _ hstep
      have hr := matchList_inc_facts _ _ _ _ hrec
      rw [h.1] at hr
      rw [← h.2.1] at hc'
      simp only [List.mem_cons] at hc'
      cases hc' with
      | inr hc'₂ =>
          have hact' : active (matchList now (matchStep now inc c).1 cs).1
              now = true := by
            rw [h.1]; exact hact
          have hside' : c'.side ≠
              (matchList now (matchStep now inc c).1 cs).1.side := by
            rw [h.1]; exact hside
          have hgoal := ih _ _ _ hrec hact' c' hc'₂ hside' hactc
          rwa [h.1] at hgoal
      | inl hc'eq =>
          -- c' is the updated head candidate.
          rw [hc'eq] at hactc hside
          rw [hc'eq]
          cases hfopt : (matchStep now inc c).2.2 with
          | some f₀ =>
              rw [hfopt] at hstep
              have hspec := matchStep_spec hstep
              cases hspec.2.2.2.1 with
              | inl hz =>
                  have hpos := (active_facts hact).2.2.2
                  have hle := hr.2.2.2.2.2.2.1
                  omega
              | inr hz =>
                  have hpos := (active_facts hactc).2.2.2
                  rw [hz] at hpos
                  exact absurd hpos (by decide)
          | none =>
              rw [hfopt] at hstep
              obtain ⟨hn1, hn2⟩ := matchStep_fst_snd_of_none hstep
              by_cases hside' : c.side = inc.side
              · have hcontra : (matchStep now inc c).2.1.side = inc'.side :=
                  hc.2.1.trans (hside'.trans (hr.2.1.trans hs.2.1).symm)
                exact absurd hcontra hside
              · by_cases hact' : active c now = true ∧ active inc now = true
                · by_cases hcross' : crossesPair inc c = true
                  · rw [matchStep_eq_fill hside' hact'.1 hact'.2 hcross']
                      at hstep
                    simp at hstep
                  · have hcross'' : crossesPair inc c = false := by
                      cases hcc : crossesPair inc c
                      · rfl
                      · exact absurd hcc hcross'
                    rw [crossesPair_congr
                      ⟨hr.2.1.trans hs.2.1, hr.2.2.1.trans hs.2.2.1,
                        hr.2.2.2.1.trans hs.2.2.2.1⟩
                      ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1⟩]
                    exact hcross''
                · have hdis : active c now = false ∨
                      active inc now = false := by
                    cases ha1 : active c now
                    · exact Or.inl rfl
                    · cases ha2 : active inc now
                      · exact Or.inr rfl
                      · exact absurd ⟨ha1, ha2⟩ hact'
                  cases hdis with
                  | inl hf =>
                      have hfc : active (matchStep now inc c).2.1 now = false := by
                        rw [hn2]; exact hf
                      rw [hfc] at hactc
                      cases hactc
                  | inr hf =>
                      cases active_eq_false_facts hf with
                      | inl hv =>
                          have hvv : valid inc' = valid inc := by
                            unfold valid
                            rw [hr.2.2.1.trans hs.2.2.1,
                              hr.2.2.2.1.trans hs.2.2.2.1]
                          have hfi : active inc' now = false := by
                            simp [active, hvv, hv]
                          rw [hfi] at hact
                          simp at hact
                      | inr hrest =>
                      cases hrest with
                      | inl hlt =>
                          exact absurd (active_facts hact).2.1
                            (by rwa [← hr.2.2.2.2.1.trans hs.2.2.2.2.1] at hlt)
                      | inr hrest₂ =>
                      cases hrest₂ with
                      | inl hz =>
                          have h1 := hr.2.2.2.2.2.2.2
                          have h2 := hs.2.2.2.2.2.2.2
                          have h3 := (active_facts hact).2.2.1
                          omega
                      | inr hz =>
                          have h1 := hr.2.2.2.2.2.2.1
                          have h2 := hs.2.2.2.2.2.2.1
                          have h3 := (active_facts hact).2.2.2
                          omega

/-! ## State: commitments, book, balances, escrow

The chain-visible state mirrors the router program: a commitment
account per order (user, hash, timestamp, settled-so-far, status) —
the order itself is NOT in it. The book and the reveals (salts) live
inside the TEE/matcher boundary; balances are the vault's free
(sell-token) balances per user; escrow is what resting orders still
hold, computed from the book. -/

inductive Status where
  | active | settled | cancelled
deriving DecidableEq, Repr

/-- The on-chain commitment account (the router's packed 83-byte
    account): user, commitment hash, commit timestamp, cumulative
    settled sell-token amount, status. -/
structure Commitment where
  user : Nat
  hash : ByteArray
  ts : Nat
  settledSell : Nat
  status : Status

/-- A settlement receipt — the model's stand-in for the router's
    TeeReceipt account / a clawd-tee receipt: id, matched order ids,
    amounts, and a batch digest. The digest is a plain SHA-256 of
    the settlement record (see the file header: NOT a TEE
    attestation; clawd-tee's Ed25519 receipts anchored in a
    TeeProofV2 PDA are the production mechanism). -/
structure Receipt where
  id : Nat
  sellId : Nat
  buyId : Nat
  baseQty : Nat
  quoteQty : Nat
  batchHash : ByteArray

structure State where
  commits : List (Nat × Commitment)
  book : List Order
  reveals : List (Nat × ByteArray)
  baseBal : List (Nat × Nat)
  quoteBal : List (Nat × Nat)
  receipts : List Receipt
  nextSeq : Nat

/-- Free balance of user `u` in an assoc-list ledger (0 if absent). -/
def balOf : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (k, v) :: t, u => if k = u then v else balOf t u

def addBal : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], u, n => [(u, n)]
  | (k, v) :: t, u, n => if k = u then (k, v + n) :: t else (k, v) :: addBal t u n

def subBal : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], _, _ => []
  | (k, v) :: t, u, n => if k = u then (k, v - n) :: t else (k, v) :: subBal t u n

def sumBal : List (Nat × Nat) → Nat
  | [] => 0
  | (_, v) :: t => v + sumBal t

theorem sumBal_addBal (n u : Nat) : ∀ b : List (Nat × Nat),
    sumBal (addBal b u n) = sumBal b + n := by
  intro b
  induction b with
  | nil => simp [addBal, sumBal]
  | cons kv t ih =>
      obtain ⟨k, v⟩ := kv
      by_cases hku : k = u
      · simp only [addBal, sumBal, hku, if_true]; omega
      · simp only [addBal, sumBal, hku, if_false, ih]; omega

theorem balOf_addBal_self (n : Nat) : ∀ (b : List (Nat × Nat)) (u : Nat),
    balOf (addBal b u n) u = balOf b u + n := by
  intro b u
  induction b with
  | nil => simp [addBal, balOf]
  | cons kv t ih =>
      obtain ⟨k, v⟩ := kv
      by_cases hku : k = u
      · simp [addBal, balOf, hku]
      · simp [addBal, balOf, hku, ih]

theorem balOf_addBal_ne (n : Nat) : ∀ (b : List (Nat × Nat)) (u u' : Nat),
    u ≠ u' → balOf (addBal b u n) u' = balOf b u' := by
  intro b u u' hu
  induction b with
  | nil => simp [addBal, balOf, hu]
  | cons kv t ih =>
      obtain ⟨k, v⟩ := kv
      by_cases hku : k = u
      · subst hku
        simp [addBal, balOf, hu]
      · by_cases hku' : k = u'
        · subst hku'
          simp [addBal, balOf, hku]
        · simp [addBal, balOf, hku, hku', ih]

theorem balOf_le_sumBal : ∀ (b : List (Nat × Nat)) (u : Nat),
    balOf b u ≤ sumBal b := by
  intro b u
  induction b with
  | nil => simp [balOf, sumBal]
  | cons kv t ih =>
      obtain ⟨k, v⟩ := kv
      by_cases hku : k = u
      · simp only [balOf, sumBal, hku, if_true]; omega
      · simp only [balOf, sumBal, hku, if_false]; omega

theorem sumBal_subBal (n u : Nat) : ∀ b : List (Nat × Nat),
    n ≤ balOf b u → sumBal (subBal b u n) = sumBal b - n := by
  intro b hb
  induction b with
  | nil => simp only [balOf] at hb; simp only [subBal, sumBal]; omega
  | cons kv t ih =>
      obtain ⟨k, v⟩ := kv
      by_cases hku : k = u
      · simp only [balOf, hku, if_true] at hb
        simp only [subBal, sumBal, hku, if_true]; omega
      · simp only [balOf, hku, if_false] at hb
        simp only [subBal, sumBal, hku, if_false]
        have hle : n ≤ sumBal t := Nat.le_trans hb (balOf_le_sumBal t u)
        rw [ih hb]; omega

/-- Look an order up by id (first match — ids are unique in any book
    built by `commitOrder`, which rejects duplicates). -/
def findOrder : List Order → Nat → Option Order
  | [], _ => none
  | o :: os, id => if o.id = id then some o else findOrder os id

theorem findOrder_id : ∀ {os : List Order} {id : Nat} {o : Order},
    findOrder os id = some o → o.id = id := by
  intro os
  induction os with
  | nil => intro id o h; simp [findOrder] at h
  | cons x xs ih =>
      intro id o h
      simp only [findOrder] at h
      by_cases hx : x.id = id
      · rw [if_pos hx] at h
        simp only [Option.some.injEq] at h
        rw [← h]; exact hx
      · rw [if_neg hx] at h
        exact ih h

theorem findOrder_mem : ∀ {os : List Order} {id : Nat} {o : Order},
    findOrder os id = some o → o ∈ os := by
  intro os
  induction os with
  | nil => intro id o h; simp [findOrder] at h
  | cons x xs ih =>
      intro id o h
      simp only [findOrder] at h
      by_cases hx : x.id = id
      · rw [if_pos hx] at h
        simp only [Option.some.injEq] at h
        rw [h]; exact List.mem_cons_self
      · rw [if_neg hx] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- Replace the first order with the given id. -/
def updateOrder : List Order → Order → List Order
  | [], _ => []
  | o :: os, o' => if o.id = o'.id then o' :: os else o :: updateOrder os o'

theorem updateOrder_mem : ∀ {os : List Order} {o' o : Order},
    o ∈ updateOrder os o' → o = o' ∨ o ∈ os := by
  intro os
  induction os with
  | nil => intro o' o h; simp [updateOrder] at h
  | cons x xs ih =>
      intro o' o h
      simp only [updateOrder] at h
      by_cases hx : x.id = o'.id
      · rw [if_pos hx] at h
        simp only [List.mem_cons] at h
        cases h with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (List.mem_cons_of_mem _ h)
      · rw [if_neg hx] at h
        simp only [List.mem_cons] at h
        cases h with
        | inl h => exact Or.inr (h ▸ List.mem_cons_self)
        | inr h =>
            cases ih h with
            | inl h => exact Or.inl h
            | inr h => exact Or.inr (List.mem_cons_of_mem _ h)

theorem findOrder_updateOrder : ∀ {os : List Order} {o' o : Order},
    findOrder os o'.id = some o →
    findOrder (updateOrder os o') o'.id = some o' := by
  intro os
  induction os with
  | nil => intro o' o h; simp [findOrder] at h
  | cons x xs ih =>
      intro o' o h
      simp only [findOrder] at h
      by_cases hx : x.id = o'.id
      · rw [if_pos hx] at h
        simp only [updateOrder, hx, if_true, findOrder, if_true]
      · rw [if_neg hx] at h
        simp only [updateOrder, hx, if_false, findOrder]
        exact ih h

def findCommit : List (Nat × Commitment) → Nat → Option Commitment
  | [], _ => none
  | (k, c) :: t, id => if k = id then some c else findCommit t id

def updateCommit (cs : List (Nat × Commitment)) (id : Nat)
    (c : Commitment) : List (Nat × Commitment) :=
  cs.map (fun p => if p.1 = id then (id, c) else p)

def findSalt : List (Nat × ByteArray) → Nat → Option ByteArray
  | [], _ => none
  | (k, s) :: t, id => if k = id then some s else findSalt t id

/-- Remove the first order with the given id. -/
def removeOrder : List Order → Nat → List Order
  | [], _ => []
  | o :: os, id => if o.id = id then os else o :: removeOrder os id

/-- What an order still escrows in the base token: a resting sell's
    unsold base. (Buys escrow quote — see `contribQuote`.) -/
def contribBase (o : Order) : Nat :=
  if o.side = .sell then remainingSell o else 0

/-- What an order still escrows in the quote token: a resting buy's
    unspent quote (its sell token is quote). -/
def contribQuote (o : Order) : Nat :=
  if o.side = .buy then remainingSell o else 0

def escrowBase : List Order → Nat
  | [] => 0
  | o :: os => contribBase o + escrowBase os

def escrowQuote : List Order → Nat
  | [] => 0
  | o :: os => contribQuote o + escrowQuote os

/-- Total base in the system: free balances + resting escrow. The
    conservation theorems say the protocol operations preserve it —
    no value is created or destroyed. -/
def totalBase (st : State) : Nat := sumBal st.baseBal + escrowBase st.book

def totalQuote (st : State) : Nat := sumBal st.quoteBal + escrowQuote st.book

theorem escrowBase_updateOrder : ∀ {os : List Order} {o' o : Order},
    findOrder os o'.id = some o →
    contribBase o + escrowBase (updateOrder os o') =
      contribBase o' + escrowBase os := by
  intro os
  induction os with
  | nil => intro o' o h; simp [findOrder] at h
  | cons x xs ih =>
      intro o' o h
      simp only [findOrder] at h
      by_cases hx : x.id = o'.id
      · rw [if_pos hx] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [updateOrder, hx, if_true, escrowBase]; omega
      · rw [if_neg hx] at h
        simp only [updateOrder, hx, if_false, escrowBase]
        have hih := ih h
        omega

theorem escrowQuote_updateOrder : ∀ {os : List Order} {o' o : Order},
    findOrder os o'.id = some o →
    contribQuote o + escrowQuote (updateOrder os o') =
      contribQuote o' + escrowQuote os := by
  intro os
  induction os with
  | nil => intro o' o h; simp [findOrder] at h
  | cons x xs ih =>
      intro o' o h
      simp only [findOrder] at h
      by_cases hx : x.id = o'.id
      · rw [if_pos hx] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [updateOrder, hx, if_true, escrowQuote]; omega
      · rw [if_neg hx] at h
        simp only [updateOrder, hx, if_false, escrowQuote]
        have hih := ih h
        omega

theorem escrowBase_removeOrder : ∀ {os : List Order} {id : Nat} {o : Order},
    findOrder os id = some o →
    contribBase o + escrowBase (removeOrder os id) = escrowBase os := by
  intro os
  induction os with
  | nil => intro id o h; simp [findOrder] at h
  | cons x xs ih =>
      intro id o h
      simp only [findOrder] at h
      by_cases hx : x.id = id
      · rw [if_pos hx] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [removeOrder, hx, if_true, escrowBase]
      · rw [if_neg hx] at h
        simp only [removeOrder, hx, if_false, escrowBase]
        have hih := ih h
        omega

theorem escrowQuote_removeOrder : ∀ {os : List Order} {id : Nat} {o : Order},
    findOrder os id = some o →
    contribQuote o + escrowQuote (removeOrder os id) = escrowQuote os := by
  intro os
  induction os with
  | nil => intro id o h; simp [findOrder] at h
  | cons x xs ih =>
      intro id o h
      simp only [findOrder] at h
      by_cases hx : x.id = id
      · rw [if_pos hx] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [removeOrder, hx, if_true, escrowQuote]
      · rw [if_neg hx] at h
        simp only [removeOrder, hx, if_false, escrowQuote]
        have hih := ih h
        omega

theorem escrowBase_append_single : ∀ (os : List Order) (o : Order),
    escrowBase (os ++ [o]) = escrowBase os + contribBase o := by
  intro os
  induction os with
  | nil => intro o; simp [escrowBase]
  | cons x xs ih =>
      intro o
      simp only [List.cons_append, escrowBase, ih]; omega

theorem escrowQuote_append_single : ∀ (os : List Order) (o : Order),
    escrowQuote (os ++ [o]) = escrowQuote os + contribQuote o := by
  intro os
  induction os with
  | nil => intro o; simp [escrowQuote]
  | cons x xs ih =>
      intro o
      simp only [List.cons_append, escrowQuote, ih]; omega

/-! ## Settlement

`finalize` closes out a fully-traded order, `verifyFill` is the
settlement gate (the model's combined circuit + router checks), and
`settle` is `ProveAndSettle`: look everything up, verify, apply. -/

/-- Close out an order that has nothing left to trade: release its
    escrow — the leftover sell-token amount is refunded to the
    owner's free balance — and top its settled counter up to the
    full committed amount so its escrow contribution becomes zero.
    Returns (order, refund, closed?). -/
def finalize (o : Order) : Order × Nat × Bool :=
  if remainingBase o = 0 || remainingSell o = 0
  then ({ o with filledSell := o.sellAmt }, remainingSell o, true)
  else (o, 0, false)

theorem finalize_cases (o : Order) :
    (finalize o = ({ o with filledSell := o.sellAmt }, remainingSell o, true) ∧
      (remainingBase o = 0 ∨ remainingSell o = 0)) ∨
    (finalize o = (o, 0, false) ∧ remainingBase o ≠ 0 ∧ remainingSell o ≠ 0) := by
  unfold finalize
  by_cases hc : (remainingBase o = 0 || remainingSell o = 0) = true
  · rw [if_pos hc]
    refine Or.inl ⟨rfl, ?_⟩
    rw [Bool.or_eq_true] at hc
    cases hc with
    | inl h => exact Or.inl (of_decide_eq_true h)
    | inr h => exact Or.inr (of_decide_eq_true h)
  · rw [if_neg hc]
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · intro hz
      apply hc
      simp [hz]
    · intro hz
      apply hc
      simp [hz]

theorem finalize_accounting (o : Order) :
    (finalize o).2.1 + remainingSell (finalize o).1 = remainingSell o := by
  cases finalize_cases o with
  | inl h =>
      rw [h.1]
      simp [remainingSell]
  | inr h =>
      rw [h.1]
      simp

theorem finalize_id (o : Order) : (finalize o).1.id = o.id := by
  cases finalize_cases o with
  | inl h => rw [h.1]
  | inr h => rw [h.1]

theorem finalize_side (o : Order) : (finalize o).1.side = o.side := by
  cases finalize_cases o with
  | inl h => rw [h.1]
  | inr h => rw [h.1]

theorem finalize_user (o : Order) : (finalize o).1.user = o.user := by
  cases finalize_cases o with
  | inl h => rw [h.1]
  | inr h => rw [h.1]

theorem finalize_filledBuy (o : Order) :
    (finalize o).1.filledBuy = o.filledBuy := by
  cases finalize_cases o with
  | inl h => rw [h.1]
  | inr h => rw [h.1]

theorem finalize_sellAmt (o : Order) : (finalize o).1.sellAmt = o.sellAmt := by
  cases finalize_cases o with
  | inl h => rw [h.1]
  | inr h => rw [h.1]

theorem finalize_minBuy (o : Order) : (finalize o).1.minBuy = o.minBuy := by
  cases finalize_cases o with
  | inl h => rw [h.1]
  | inr h => rw [h.1]

theorem finalize_closed_filledSell {o : Order}
    (h : (finalize o).2.2 = true) : (finalize o).1.filledSell = o.sellAmt := by
  cases finalize_cases o with
  | inl h' => rw [h'.1]
  | inr h' =>
      rw [h'.1] at h
      simp at h

theorem finalize_not_closed {o : Order} (h : (finalize o).2.2 = false) :
    (finalize o).1 = o ∧ (finalize o).2.1 = 0 ∧
    remainingBase o ≠ 0 ∧ remainingSell o ≠ 0 := by
  cases finalize_cases o with
  | inl h' =>
      rw [h'.1] at h
      simp at h
  | inr h' =>
      rw [h'.1]
      exact ⟨rfl, rfl, h'.2.1, h'.2.2⟩

/-- The settlement gate: everything the Groth16 circuit proves and
    the router program checks, as one boolean. `s`/`b` are the
    revealed sell/buy orders, `sc`/`bc` their on-chain commitments,
    `ss`/`bs` the revealed salts, `sFill` the seller's fill amount
    (base) and `bFill` the buyer's fill amount (quote) — the
    circuit's public fill amounts. Checks, in order: sides; both
    commitments active; commitment owners match the orders; **both
    reveals open the commitments** (hash of revealed order + salt
    equals the stored hash — the circuit's commitment-equality
    constraints); neither order expired; fills positive; no overfill
    on either side (fill + settled-so-far ≤ committed); the
    circuit's two proportional slippage inequalities. -/
def verifyFill (s b : Order) (sc bc : Commitment) (ss bs : ByteArray)
    (sFill bFill now : Nat) : Bool :=
  s.side = .sell && b.side = .buy &&
  sc.status = .active && bc.status = .active &&
  sc.user = s.user && bc.user = b.user &&
  bytesEq (commitOf s ss) sc.hash && bytesEq (commitOf b bs) bc.hash &&
  now < s.expiresAt && now < b.expiresAt &&
  0 < sFill && 0 < bFill &&
  sFill + s.filledSell ≤ s.sellAmt && bFill + b.filledSell ≤ b.sellAmt &&
  sFill * s.minBuy ≤ bFill * s.sellAmt && bFill * b.minBuy ≤ sFill * b.sellAmt

theorem verifyFill_facts {s b : Order} {sc bc : Commitment}
    {ss bs : ByteArray} {sFill bFill now : Nat}
    (h : verifyFill s b sc bc ss bs sFill bFill now = true) :
    s.side = .sell ∧ b.side = .buy ∧
    sc.status = .active ∧ bc.status = .active ∧
    sc.user = s.user ∧ bc.user = b.user ∧
    bytesEq (commitOf s ss) sc.hash = true ∧
    bytesEq (commitOf b bs) bc.hash = true ∧
    now < s.expiresAt ∧ now < b.expiresAt ∧
    0 < sFill ∧ 0 < bFill ∧
    sFill + s.filledSell ≤ s.sellAmt ∧ bFill + b.filledSell ≤ b.sellAmt ∧
    sFill * s.minBuy ≤ bFill * s.sellAmt ∧
    bFill * b.minBuy ≤ sFill * b.sellAmt := by
  unfold verifyFill at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem applyFill_filledSell (o : Order) (f : Fill) :
    (applyFill o f).filledSell =
      if o.side = .sell then o.filledSell + f.baseQty
      else o.filledSell + f.quoteQty := by
  obtain ⟨id, user, side, sellAmt, minBuy, exp, seq, fs, fb⟩ := o
  cases side <;> rfl

theorem applyFill_filledBuy (o : Order) (f : Fill) :
    (applyFill o f).filledBuy =
      if o.side = .sell then o.filledBuy + f.quoteQty
      else o.filledBuy + f.baseQty := by
  obtain ⟨id, user, side, sellAmt, minBuy, exp, seq, fs, fb⟩ := o
  cases side <;> rfl

theorem remainingSell_applyFill_sell {o : Order} (hside : o.side = .sell)
    (f : Fill) : remainingSell (applyFill o f) = remainingSell o - f.baseQty := by
  show (applyFill o f).sellAmt - (applyFill o f).filledSell =
    o.sellAmt - o.filledSell - f.baseQty
  rw [(applyFill_rates o f).1, applyFill_filledSell, if_pos hside, Nat.sub_sub]

theorem remainingSell_applyFill_buy {o : Order} (hside : o.side = .buy)
    (f : Fill) : remainingSell (applyFill o f) = remainingSell o - f.quoteQty := by
  show (applyFill o f).sellAmt - (applyFill o f).filledSell =
    o.sellAmt - o.filledSell - f.quoteQty
  rw [(applyFill_rates o f).1, applyFill_filledSell, if_neg (by
    intro hcon
    rw [hside] at hcon
    exact Side.noConfusion hcon), Nat.sub_sub]

/-- Apply a verified settlement: fill both orders (with close-out),
    move the tokens (buyer receives the base, seller receives the
    quote, close-out refunds go back to each owner), update both
    commitments' settled counters and statuses, append the receipt.
    The receipt's batch hash is a plain SHA-256 digest of the
    settlement record — a stand-in for the clawd-tee receipt, not an
    attestation. -/
def settleApply (st : State) (s b : Order) (sc bc : Commitment)
    (sFill bFill : Nat) : State :=
  let f : Fill := ⟨s.id, b.id, sFill, bFill⟩
  let s1 := applyFill s f
  let b1 := applyFill b f
  let sc' : Commitment := { sc with settledSell := sc.settledSell + sFill, status := if (finalize s1).2.2 then .settled else .active }
  let bc' : Commitment := { bc with settledSell := bc.settledSell + bFill, status := if (finalize b1).2.2 then .settled else .active }
  { st with
    book := updateOrder (updateOrder st.book (finalize s1).1) (finalize b1).1,
    commits := updateCommit (updateCommit st.commits s.id sc') b.id bc',
    baseBal := addBal (addBal st.baseBal b.user sFill) s.user (finalize s1).2.1,
    quoteBal := addBal (addBal st.quoteBal s.user bFill) b.user (finalize b1).2.1,
    receipts := st.receipts ++ [⟨st.receipts.length, s.id, b.id, sFill, bFill,
        sha256 (le64 s.id ++ le64 b.id ++ le64 sFill ++ le64 bFill)⟩] }

theorem settleApply_book (st : State) (s b : Order) (sc bc : Commitment)
    (sFill bFill : Nat) :
    (settleApply st s b sc bc sFill bFill).book =
      updateOrder (updateOrder st.book
        (finalize (applyFill s ⟨s.id, b.id, sFill, bFill⟩)).1)
        (finalize (applyFill b ⟨s.id, b.id, sFill, bFill⟩)).1 := rfl

theorem settleApply_baseBal (st : State) (s b : Order) (sc bc : Commitment)
    (sFill bFill : Nat) :
    (settleApply st s b sc bc sFill bFill).baseBal =
      addBal (addBal st.baseBal b.user sFill) s.user
        (finalize (applyFill s ⟨s.id, b.id, sFill, bFill⟩)).2.1 := rfl

theorem settleApply_quoteBal (st : State) (s b : Order) (sc bc : Commitment)
    (sFill bFill : Nat) :
    (settleApply st s b sc bc sFill bFill).quoteBal =
      addBal (addBal st.quoteBal s.user bFill) b.user
        (finalize (applyFill b ⟨s.id, b.id, sFill, bFill⟩)).2.1 := rfl

/-- Settle a matched pair — the model's `ProveAndSettle`: look up
    both orders, both commitments, and both revealed salts; run the
    full verification gate; only then apply. Any failure → `none`
    (the instruction fails; the state is untouched). -/
def settle (st : State) (sellId buyId sFill bFill now : Nat) : Option State :=
  match findOrder st.book sellId, findOrder st.book buyId,
      findCommit st.commits sellId, findCommit st.commits buyId,
      findSalt st.reveals sellId, findSalt st.reveals buyId with
  | some s, some b, some sc, some bc, some ss, some bs =>
      if verifyFill s b sc bc ss bs sFill bFill now
      then some (settleApply st s b sc bc sFill bFill)
      else none
  | _, _, _, _, _, _ => none

theorem findOrder_updateOrder_of_ne : ∀ {os : List Order} {o' : Order}
    {id : Nat}, o'.id ≠ id →
    findOrder (updateOrder os o') id = findOrder os id := by
  intro os
  induction os with
  | nil => intro o' id hne; rfl
  | cons x xs ih =>
      intro o' id hne
      by_cases hx : x.id = o'.id
      · simp only [updateOrder, hx, if_true, findOrder]
        rw [if_neg hne, if_neg (hx ▸ hne)]
      · simp only [updateOrder, hx, if_false, findOrder]
        by_cases hx2 : x.id = id
        · rw [if_pos hx2, if_pos hx2]
        · rw [if_neg hx2, if_neg hx2, ih hne]

/-- Decomposition of a successful settle: all six lookups succeeded,
    the gate passed, and the result is exactly `settleApply`. -/
theorem settle_some_facts {st : State} {sellId buyId sFill bFill now : Nat}
    {st' : State} (h : settle st sellId buyId sFill bFill now = some st') :
    ∃ s b sc bc ss bs,
      findOrder st.book sellId = some s ∧ findOrder st.book buyId = some b ∧
      findCommit st.commits sellId = some sc ∧
      findCommit st.commits buyId = some bc ∧
      findSalt st.reveals sellId = some ss ∧
      findSalt st.reveals buyId = some bs ∧
      verifyFill s b sc bc ss bs sFill bFill now = true ∧
      st' = settleApply st s b sc bc sFill bFill := by
  unfold settle at h
  cases hf1 : findOrder st.book sellId with
  | none =>
      simp only [hf1] at h
      cases h
  | some s =>
  cases hf2 : findOrder st.book buyId with
  | none =>
      simp only [hf1, hf2] at h
      cases h
  | some b =>
  cases hf3 : findCommit st.commits sellId with
  | none =>
      simp only [hf1, hf2, hf3] at h
      cases h
  | some sc =>
  cases hf4 : findCommit st.commits buyId with
  | none =>
      simp only [hf1, hf2, hf3, hf4] at h
      cases h
  | some bc =>
  cases hf5 : findSalt st.reveals sellId with
  | none =>
      simp only [hf1, hf2, hf3, hf4, hf5] at h
      cases h
  | some ss =>
  cases hf6 : findSalt st.reveals buyId with
  | none =>
      simp only [hf1, hf2, hf3, hf4, hf5, hf6] at h
      cases h
  | some bs =>
      simp only [hf1, hf2, hf3, hf4, hf5, hf6] at h
      cases hv : verifyFill s b sc bc ss bs sFill bFill now
      · rw [if_neg (by simp [hv])] at h
        cases h
      · rw [if_pos hv] at h
        simp only [Option.some.injEq] at h
        exact ⟨s, b, sc, bc, ss, bs, rfl, rfl, rfl, rfl, rfl, rfl, hv, h.symm⟩

/-- **Settlement opens commitments.** A settle can only succeed when
    both orders were found, both commitments were found, and the
    revealed (order, salt) pairs hash to exactly the stored
    commitment hashes — the model's reveal/verify step. -/
theorem settle_opens {st : State} {sellId buyId sFill bFill now : Nat}
    {st' : State} (h : settle st sellId buyId sFill bFill now = some st') :
    ∃ s b sc bc ss bs,
      findOrder st.book sellId = some s ∧ findOrder st.book buyId = some b ∧
      findCommit st.commits sellId = some sc ∧
      findCommit st.commits buyId = some bc ∧
      findSalt st.reveals sellId = some ss ∧
      findSalt st.reveals buyId = some bs ∧
      bytesEq (commitOf s ss) sc.hash = true ∧
      bytesEq (commitOf b bs) bc.hash = true := by
  obtain ⟨s, b, sc, bc, ss, bs, hf1, hf2, hf3, hf4, hf5, hf6, hv, -⟩ :=
    settle_some_facts h
  have vf := verifyFill_facts hv
  exact ⟨s, b, sc, bc, ss, bs, hf1, hf2, hf3, hf4, hf5, hf6,
    vf.2.2.2.2.2.2.1, vf.2.2.2.2.2.2.2.1⟩

/-- **Settlement conservation.** A successful settle preserves the
    total base and the total quote in the system (free balances +
    resting escrow): the fill moves tokens between the two owners,
    escrow releases exactly what the fill consumed plus any close-out
    refund, and nothing is created or destroyed. -/
theorem settle_conservation {st : State} {sellId buyId sFill bFill now : Nat}
    {st' : State} (h : settle st sellId buyId sFill bFill now = some st') :
    totalBase st' = totalBase st ∧ totalQuote st' = totalQuote st := by
  obtain ⟨s, b, sc, bc, ss, bs, hf1, hf2, hf3, hf4, hf5, hf6, hv, rfl⟩ :=
    settle_some_facts h
  have vf := verifyFill_facts hv
  have hsid : s.id = sellId := findOrder_id hf1
  have hbid : b.id = buyId := findOrder_id hf2
  have hne : sellId ≠ buyId := by
    intro he
    rw [← he] at hf2
    rw [hf1] at hf2
    simp only [Option.some.injEq] at hf2
    subst hf2
    have hsb : s.side = .buy := vf.2.1
    rw [vf.1] at hsb
    exact Side.noConfusion hsb
  have hs1rs : remainingSell (applyFill s ⟨s.id, b.id, sFill, bFill⟩) =
      remainingSell s - sFill :=
    remainingSell_applyFill_sell vf.1 _
  have hb1rs : remainingSell (applyFill b ⟨s.id, b.id, sFill, bFill⟩) =
      remainingSell b - bFill :=
    remainingSell_applyFill_buy vf.2.1 _
  have haccs := finalize_accounting (applyFill s ⟨s.id, b.id, sFill, bFill⟩)
  have haccb := finalize_accounting (applyFill b ⟨s.id, b.id, sFill, bFill⟩)
  have hcs : contribBase s = remainingSell s := by
    unfold contribBase; rw [if_pos vf.1]
  have hcs2 : contribBase (finalize (applyFill s ⟨s.id, b.id, sFill, bFill⟩)).1 =
      remainingSell (finalize (applyFill s ⟨s.id, b.id, sFill, bFill⟩)).1 := by
    unfold contribBase
    rw [if_pos ((finalize_side (applyFill s ⟨s.id, b.id, sFill, bFill⟩)).trans ((applyFill_side s ⟨s.id, b.id, sFill, bFill⟩).trans vf.1))]
  have hcb : contribBase b = 0 := by
    unfold contribBase
    rw [if_neg (by
      intro hcon
      rw [vf.2.1] at hcon
      exact Side.noConfusion hcon)]
  have hcb2 : contribBase (finalize (applyFill b ⟨s.id, b.id, sFill, bFill⟩)).1 =
      0 := by
    unfold contribBase
    rw [if_neg (by
      intro hcon
      rw [(finalize_side _).trans ((applyFill_side _ _).trans vf.2.1)] at hcon
      exact Side.noConfusion hcon)]
  have hcq : contribQuote b = remainingSell b := by
    unfold contribQuote; rw [if_pos vf.2.1]
  have hcq2 : contribQuote (finalize (applyFill b ⟨s.id, b.id, sFill, bFill⟩)).1 =
      remainingSell (finalize (applyFill b ⟨s.id, b.id, sFill, bFill⟩)).1 := by
    unfold contribQuote
    rw [if_pos ((finalize_side (applyFill b ⟨s.id, b.id, sFill, bFill⟩)).trans ((applyFill_side b ⟨s.id, b.id, sFill, bFill⟩).trans vf.2.1))]
  have hcs0 : contribQuote s = 0 := by
    unfold contribQuote
    rw [if_neg (by
      intro hcon
      rw [vf.1] at hcon
      exact Side.noConfusion hcon)]
  have hcs20 : contribQuote (finalize (applyFill s ⟨s.id, b.id, sFill, bFill⟩)).1 =
      0 := by
    unfold contribQuote
    rw [if_neg (by
      intro hcon
      rw [(finalize_side _).trans ((applyFill_side _ _).trans vf.1)] at hcon
      exact Side.noConfusion hcon)]
  have hfind_s2 : findOrder st.book
      (finalize (applyFill s ⟨s.id, b.id, sFill, bFill⟩)).1.id = some s := by
    rw [finalize_id, applyFill_id, hsid]; exact hf1
  have hne2 : (finalize (applyFill s ⟨s.id, b.id, sFill, bFill⟩)).1.id ≠
      b.id := by
    rw [finalize_id, applyFill_id, hsid, hbid]; exact hne
  have hfind_b2 : findOrder
      (updateOrder st.book (finalize (applyFill s ⟨s.id, b.id, sFill, bFill⟩)).1)
      (finalize (applyFill b ⟨s.id, b.id, sFill, bFill⟩)).1.id = some b := by
    rw [finalize_id, applyFill_id, findOrder_updateOrder_of_ne hne2, hbid]
    exact hf2
  have eB1 := escrowBase_updateOrder hfind_b2
  have eB2 := escrowBase_updateOrder hfind_s2
  have eQ1 := escrowQuote_updateOrder hfind_b2
  have eQ2 := escrowQuote_updateOrder hfind_s2
  have hsumB : sumBal (settleApply st s b sc bc sFill bFill).baseBal =
      sumBal st.baseBal + sFill +
        (finalize (applyFill s ⟨s.id, b.id, sFill, bFill⟩)).2.1 := by
    rw [settleApply_baseBal, sumBal_addBal, sumBal_addBal]
  have hsumQ : sumBal (settleApply st s b sc bc sFill bFill).quoteBal =
      sumBal st.quoteBal + bFill +
        (finalize (applyFill b ⟨s.id, b.id, sFill, bFill⟩)).2.1 := by
    rw [settleApply_quoteBal, sumBal_addBal, sumBal_addBal]
  have hremS : remainingSell s = s.sellAmt - s.filledSell := rfl
  have hremB : remainingSell b = b.sellAmt - b.filledSell := rfl
  have h13 : sFill + s.filledSell ≤ s.sellAmt := vf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h14 : bFill + b.filledSell ≤ b.sellAmt := vf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  constructor
  · unfold totalBase
    rw [settleApply_book]
    omega
  · unfold totalQuote
    rw [settleApply_book]
    omega

theorem remainingBase_of_sell {o : Order} (hside : o.side = .sell) :
    remainingBase o = o.sellAmt - o.filledSell := by
  obtain ⟨id, user, side, sellAmt, minBuy, exp, seq, fs, fb⟩ := o
  subst hside
  rfl

theorem remainingBase_of_buy {o : Order} (hside : o.side = .buy) :
    remainingBase o = o.minBuy - o.filledBuy := by
  obtain ⟨id, user, side, sellAmt, minBuy, exp, seq, fs, fb⟩ := o
  subst hside
  rfl

/-- The per-order soundness invariant the gate preserves: the
    settled sell amount never exceeds the committed sell amount
    (**matched quantity never exceeds either side's committed
    quantity**, on the side the program accounts), and cumulative
    fills stay proportional — the buyer-side countervalue received
    is always at least the committed floor rate times the settled
    amount (the circuit's slippage inequality, accumulated). -/
def orderInvariant (o : Order) : Prop :=
  o.filledSell ≤ o.sellAmt ∧ o.filledBuy * o.sellAmt ≥ o.filledSell * o.minBuy

theorem invariant_applyFill_sell {o : Order} (hside : o.side = .sell)
    (hinv : orderInvariant o) (f : Fill)
    (hprop : f.baseQty * o.minBuy ≤ f.quoteQty * o.sellAmt)
    (hbound : f.baseQty + o.filledSell ≤ o.sellAmt) :
    orderInvariant (applyFill o f) := by
  show (applyFill o f).filledSell ≤ (applyFill o f).sellAmt ∧
    (applyFill o f).filledBuy * (applyFill o f).sellAmt ≥
      (applyFill o f).filledSell * (applyFill o f).minBuy
  rw [(applyFill_rates o f).1, (applyFill_rates o f).2.1,
    applyFill_filledSell, applyFill_filledBuy, if_pos hside, if_pos hside]
  refine ⟨by omega, ?_⟩
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add hinv.2 hprop

theorem invariant_applyFill_buy {o : Order} (hside : o.side = .buy)
    (hinv : orderInvariant o) (f : Fill)
    (hprop : f.quoteQty * o.minBuy ≤ f.baseQty * o.sellAmt)
    (hbound : f.quoteQty + o.filledSell ≤ o.sellAmt) :
    orderInvariant (applyFill o f) := by
  show (applyFill o f).filledSell ≤ (applyFill o f).sellAmt ∧
    (applyFill o f).filledBuy * (applyFill o f).sellAmt ≥
      (applyFill o f).filledSell * (applyFill o f).minBuy
  rw [(applyFill_rates o f).1, (applyFill_rates o f).2.1,
    applyFill_filledSell, applyFill_filledBuy,
    if_neg (by
      intro hcon
      rw [hside] at hcon
      exact Side.noConfusion hcon),
    if_neg (by
      intro hcon
      rw [hside] at hcon
      exact Side.noConfusion hcon)]
  refine ⟨by omega, ?_⟩
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add hinv.2 hprop

theorem invariant_finalize_sell {o : Order} (hside : o.side = .sell)
    (hinv : orderInvariant o) : orderInvariant (finalize o).1 := by
  cases finalize_cases o with
  | inr h => rw [h.1]; exact hinv
  | inl h =>
      rw [h.1]
      have hfs : o.filledSell = o.sellAmt := by
        have hle : o.filledSell ≤ o.sellAmt := hinv.1
        cases h.2 with
        | inl hz =>
            have hr : remainingBase o = o.sellAmt - o.filledSell :=
              remainingBase_of_sell hside
            omega
        | inr hz =>
            have hr : remainingSell o = o.sellAmt - o.filledSell := rfl
            omega
      show o.sellAmt ≤ o.sellAmt ∧
        o.filledBuy * o.sellAmt ≥ o.sellAmt * o.minBuy
      refine ⟨Nat.le_refl _, ?_⟩
      have hinv2 := hinv.2
      rw [hfs] at hinv2
      exact hinv2

theorem invariant_finalize_buy {o : Order} (hside : o.side = .buy)
    (hinv : orderInvariant o) : orderInvariant (finalize o).1 := by
  cases finalize_cases o with
  | inr h => rw [h.1]; exact hinv
  | inl h =>
      rw [h.1]
      show o.sellAmt ≤ o.sellAmt ∧
        o.filledBuy * o.sellAmt ≥ o.sellAmt * o.minBuy
      refine ⟨Nat.le_refl _, ?_⟩
      cases h.2 with
      | inl hz =>
          have hr : remainingBase o = o.minBuy - o.filledBuy :=
            remainingBase_of_buy hside
          have hge : o.minBuy ≤ o.filledBuy := by omega
          calc o.sellAmt * o.minBuy = o.minBuy * o.sellAmt :=
                Nat.mul_comm _ _
            _ ≤ o.filledBuy * o.sellAmt :=
                Nat.mul_le_mul hge (Nat.le_refl _)
      | inr hz =>
          have hr : remainingSell o = o.sellAmt - o.filledSell := rfl
          have hle : o.filledSell ≤ o.sellAmt := hinv.1
          have hfs : o.filledSell = o.sellAmt := by omega
          have hinv2 := hinv.2
          rw [hfs] at hinv2
          exact hinv2

/-- **Settle preserves the per-order invariant.** Every order in the
    post-settle book — the two settled orders included — still
    satisfies `orderInvariant`. Together with `settle_conservation`
    this is the model's settlement soundness. -/
theorem settle_invariant {st : State} {sellId buyId sFill bFill now : Nat}
    {st' : State}
    (hinv : ∀ o ∈ st.book, orderInvariant o)
    (h : settle st sellId buyId sFill bFill now = some st') :
    ∀ o ∈ st'.book, orderInvariant o := by
  obtain ⟨s, b, sc, bc, ss, bs, hf1, hf2, hf3, hf4, hf5, hf6, hv, rfl⟩ :=
    settle_some_facts h
  have vf := verifyFill_facts hv
  intro o ho
  rw [settleApply_book] at ho
  cases updateOrder_mem ho with
  | inl heq =>
      rw [heq]
      exact invariant_finalize_buy
        ((applyFill_side b ⟨s.id, b.id, sFill, bFill⟩).trans vf.2.1)
        (invariant_applyFill_buy vf.2.1 (hinv b (findOrder_mem hf2))
          ⟨s.id, b.id, sFill, bFill⟩
          vf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 vf.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  | inr ho2 =>
      cases updateOrder_mem ho2 with
      | inl heq =>
          rw [heq]
          exact invariant_finalize_sell
            ((applyFill_side s ⟨s.id, b.id, sFill, bFill⟩).trans vf.1)
            (invariant_applyFill_sell vf.1 (hinv s (findOrder_mem hf1))
              ⟨s.id, b.id, sFill, bFill⟩
              vf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vf.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | inr ho3 => exact hinv o ho3

/-! ## Commit and cancel -/

/-- Commit an order — the model's `DepositAndCommit`/`CommitOnly`:
    validate, reject duplicate ids, debit the sell-token amount
    from the owner's free balance into escrow (the order rests in
    the book), store ONLY the commitment (user, hash, timestamp) on
    the chain side, and keep the reveal (the salt; the order itself
    is the book entry) inside the matcher boundary. The commitment
    hash is over the order's committed fields, which the stored
    copy shares with the submitted order (seq and fill counters are
    not committed fields). -/
def commitOrder (st : State) (o : Order) (salt : ByteArray) (now : Nat) :
    Option State :=
  if valid o && findOrder st.book o.id = none &&
      findCommit st.commits o.id = none &&
      (if o.side = .sell then balOf st.baseBal o.user
       else balOf st.quoteBal o.user) ≥ o.sellAmt
  then
    some { st with
      book := st.book ++ [{ o with seq := st.nextSeq, filledSell := 0, filledBuy := 0 }],
      commits := st.commits ++ [(o.id, ⟨o.user, commitOf o salt, now, 0,
        .active⟩)],
      reveals := st.reveals ++ [(o.id, salt)],
      baseBal := if o.side = .sell then subBal st.baseBal o.user o.sellAmt
                 else st.baseBal,
      quoteBal := if o.side = .buy then subBal st.quoteBal o.user o.sellAmt
                  else st.quoteBal,
      nextSeq := st.nextSeq + 1 }
  else none

theorem commitOrder_conservation {st : State} {o : Order} {salt : ByteArray}
    {now : Nat} {st' : State} (h : commitOrder st o salt now = some st') :
    totalBase st' = totalBase st ∧ totalQuote st' = totalQuote st := by
  unfold commitOrder at h
  by_cases hcond : (valid o && findOrder st.book o.id = none &&
      findCommit st.commits o.id = none &&
      (if o.side = .sell then balOf st.baseBal o.user
       else balOf st.quoteBal o.user) ≥ o.sellAmt) = true
  · rw [if_pos hcond] at h
    simp only [Option.some.injEq] at h
    subst h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcond
    have hbal : (if o.side = .sell then balOf st.baseBal o.user
        else balOf st.quoteBal o.user) ≥ o.sellAmt :=
      of_decide_eq_true hcond.2
    cases hs : o.side
    · -- buy: quote debited, quote escrow grows; base untouched.
      have hb : balOf st.quoteBal o.user ≥ o.sellAmt := by
        have := hbal
        rw [hs] at this
        exact this
      have hsum : sumBal (subBal st.quoteBal o.user o.sellAmt) =
          sumBal st.quoteBal - o.sellAmt := sumBal_subBal _ _ _ hb
      have hle : o.sellAmt ≤ sumBal st.quoteBal :=
        Nat.le_trans hb (balOf_le_sumBal _ _)
      have hcoB : contribBase { o with side := .buy, seq := st.nextSeq, filledSell := 0, filledBuy := 0 } = 0 := rfl
      have hcoQ : contribQuote { o with side := .buy, seq := st.nextSeq, filledSell := 0, filledBuy := 0 } = o.sellAmt := rfl
      constructor
      · show sumBal st.baseBal + escrowBase (st.book ++ _) =
          sumBal st.baseBal + escrowBase st.book
        rw [escrowBase_append_single, hcoB]
        omega
      · show sumBal (subBal st.quoteBal o.user o.sellAmt) +
            escrowQuote (st.book ++ _) =
          sumBal st.quoteBal + escrowQuote st.book
        rw [escrowQuote_append_single, hcoQ, hsum]
        omega
    · -- sell: base debited, base escrow grows; quote untouched.
      have hb : balOf st.baseBal o.user ≥ o.sellAmt := by
        have := hbal
        rw [hs] at this
        exact this
      have hsum : sumBal (subBal st.baseBal o.user o.sellAmt) =
          sumBal st.baseBal - o.sellAmt := sumBal_subBal _ _ _ hb
      have hle : o.sellAmt ≤ sumBal st.baseBal :=
        Nat.le_trans hb (balOf_le_sumBal _ _)
      have hcoB : contribBase { o with side := .sell, seq := st.nextSeq, filledSell := 0, filledBuy := 0 } = o.sellAmt := rfl
      have hcoQ : contribQuote { o with side := .sell, seq := st.nextSeq, filledSell := 0, filledBuy := 0 } = 0 := rfl
      constructor
      · show sumBal (subBal st.baseBal o.user o.sellAmt) +
            escrowBase (st.book ++ _) =
          sumBal st.baseBal + escrowBase st.book
        rw [escrowBase_append_single, hcoB, hsum]
        omega
      · show sumBal st.quoteBal + escrowQuote (st.book ++ _) =
          sumBal st.quoteBal + escrowQuote st.book
        rw [escrowQuote_append_single, hcoQ]
        omega
  · rw [if_neg hcond] at h
    cases h

/-- Cancel a resting order — the model's `Cancel`: owner-only,
    active-only; the escrowed remainder goes back to the owner's
    free balance and the commitment is marked cancelled. -/
def cancelOrder (st : State) (id : Nat) (caller : Nat) : Option State :=
  match findOrder st.book id, findCommit st.commits id with
  | some o, some c =>
      if c.user = caller && c.status = .active then
        some { st with
          book := removeOrder st.book id,
          commits := updateCommit st.commits id { c with status := .cancelled },
          baseBal := if o.side = .sell then
              addBal st.baseBal o.user (remainingSell o) else st.baseBal,
          quoteBal := if o.side = .buy then
              addBal st.quoteBal o.user (remainingSell o) else st.quoteBal }
      else none
  | _, _ => none

theorem cancelOrder_conservation {st : State} {id caller : Nat}
    {st' : State} (h : cancelOrder st id caller = some st') :
    totalBase st' = totalBase st ∧ totalQuote st' = totalQuote st := by
  unfold cancelOrder at h
  cases hf1 : findOrder st.book id with
  | none =>
      simp only [hf1] at h
      cases h
  | some o =>
  cases hf2 : findCommit st.commits id with
  | none =>
      simp only [hf1, hf2] at h
      cases h
  | some c =>
      simp only [hf1, hf2] at h
      by_cases hcond : (decide (c.user = caller) && decide (c.status = .active)) = true
      · rw [if_pos hcond] at h
        simp only [Option.some.injEq] at h
        subst h
        have eB := escrowBase_removeOrder hf1
        have eQ := escrowQuote_removeOrder hf1
        cases hs : o.side
        · -- buy: quote refunded, quote escrow shrinks.
          have hcq : contribQuote o = remainingSell o := by
            unfold contribQuote; rw [if_pos hs]
          have hcb : contribBase o = 0 := by
            unfold contribBase
            rw [if_neg (by
              intro hcon
              rw [hs] at hcon
              exact Side.noConfusion hcon)]
          constructor
          · show sumBal st.baseBal + escrowBase (removeOrder st.book id) =
              sumBal st.baseBal + escrowBase st.book
            omega
          · show sumBal (addBal st.quoteBal o.user (remainingSell o)) +
                escrowQuote (removeOrder st.book id) =
              sumBal st.quoteBal + escrowQuote st.book
            rw [sumBal_addBal]
            omega
        · -- sell: base refunded, base escrow shrinks.
          have hcb : contribBase o = remainingSell o := by
            unfold contribBase; rw [if_pos hs]
          have hcq : contribQuote o = 0 := by
            unfold contribQuote
            rw [if_neg (by
              intro hcon
              rw [hs] at hcon
              exact Side.noConfusion hcon)]
          constructor
          · show sumBal (addBal st.baseBal o.user (remainingSell o)) +
                escrowBase (removeOrder st.book id) =
              sumBal st.baseBal + escrowBase st.book
            rw [sumBal_addBal]
            omega
          · show sumBal st.quoteBal + escrowQuote (removeOrder st.book id) =
              sumBal st.quoteBal + escrowQuote st.book
            omega
      · rw [if_neg hcond] at h
        cases h

/-! ## Price-time priority: the candidate sort

The Warlock book keeps, per side, a priority queue ordered by
price then arrival. One key serves both sides of this book: the
implied rate `minBuy / sellAmt` — what the order demands per unit
it gives. A SELL is better the LOWER its rate (it asks less); a BUY
is better the HIGHER its ceiling rate `sellAmt / minBuy`, i.e. the
LOWER its reciprocal `minBuy / sellAmt`. So ascending
`minBuy / sellAmt`, ties by arrival `seq`, is exactly Warlock's
ordering on both sides. Rates are compared by cross-multiplication
— no division, no rationals. -/

/-- Priority: `a` is matched no later than `b` iff `a`'s rate is no
    worse, ties broken by earlier arrival. -/
def candLe (a b : Order) : Bool :=
  (a.minBuy * b.sellAmt < b.minBuy * a.sellAmt) ||
  (a.minBuy * b.sellAmt = b.minBuy * a.sellAmt && a.seq ≤ b.seq)

theorem candLe_refl (a : Order) : candLe a a = true := by
  simp [candLe]

theorem candLe_facts {a b : Order} (h : candLe a b = true) :
    (a.minBuy * b.sellAmt < b.minBuy * a.sellAmt) ∨
    (a.minBuy * b.sellAmt = b.minBuy * a.sellAmt ∧ a.seq ≤ b.seq) := by
  unfold candLe at h
  rw [Bool.or_eq_true] at h
  cases h with
  | inl h => exact Or.inl (of_decide_eq_true h)
  | inr h =>
      rw [Bool.and_eq_true] at h
      exact Or.inr ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

theorem candLe_of_lt {a b : Order}
    (h : a.minBuy * b.sellAmt < b.minBuy * a.sellAmt) :
    candLe a b = true := by
  unfold candLe
  simp [h]

theorem candLe_of_eq_seq {a b : Order}
    (h : a.minBuy * b.sellAmt = b.minBuy * a.sellAmt)
    (hs : a.seq ≤ b.seq) : candLe a b = true := by
  unfold candLe
  simp [h, hs]

theorem candLe_total (a b : Order) :
    candLe a b = true ∨ candLe b a = true := by
  cases Nat.lt_trichotomy (a.minBuy * b.sellAmt) (b.minBuy * a.sellAmt) with
  | inl h => exact Or.inl (candLe_of_lt h)
  | inr h =>
      cases h with
      | inl heq =>
          cases Nat.le_total a.seq b.seq with
          | inl hs => exact Or.inl (candLe_of_eq_seq heq hs)
          | inr hs => exact Or.inr (candLe_of_eq_seq heq.symm hs)
      | inr h => exact Or.inr (candLe_of_lt h)

/-- The priority key is transitive on orders with positive
    denominators — the fraction-comparison argument, carried out
    by cross-multiplication and one cancellation. -/
theorem candLe_trans {a b c : Order} (ha : 0 < a.sellAmt)
    (hb : 0 < b.sellAmt) (hc : 0 < c.sellAmt)
    (hab : candLe a b = true) (hbc : candLe b c = true) :
    candLe a c = true := by
  have e1 : (b.minBuy * a.sellAmt) * c.sellAmt =
      (b.minBuy * c.sellAmt) * a.sellAmt := by
    rw [Nat.mul_right_comm]
  have e2 : (a.minBuy * b.sellAmt) * c.sellAmt =
      (a.minBuy * c.sellAmt) * b.sellAmt := by
    rw [Nat.mul_right_comm]
  have e3 : (c.minBuy * b.sellAmt) * a.sellAmt =
      (c.minBuy * a.sellAmt) * b.sellAmt := by
    rw [Nat.mul_right_comm]
  cases candLe_facts hab with
  | inl h1 =>
      cases candLe_facts hbc with
      | inl h2 =>
          apply candLe_of_lt
          have k1 : (a.minBuy * b.sellAmt) * c.sellAmt <
              (b.minBuy * a.sellAmt) * c.sellAmt :=
            (Nat.mul_lt_mul_right hc).mpr h1
          have k2 : (b.minBuy * c.sellAmt) * a.sellAmt <
              (c.minBuy * b.sellAmt) * a.sellAmt :=
            (Nat.mul_lt_mul_right ha).mpr h2
          have hchain : (a.minBuy * c.sellAmt) * b.sellAmt <
              (c.minBuy * a.sellAmt) * b.sellAmt := by
            calc (a.minBuy * c.sellAmt) * b.sellAmt
                = (a.minBuy * b.sellAmt) * c.sellAmt := e2.symm
              _ < (b.minBuy * a.sellAmt) * c.sellAmt := k1
              _ = (b.minBuy * c.sellAmt) * a.sellAmt := e1
              _ < (c.minBuy * b.sellAmt) * a.sellAmt := k2
              _ = (c.minBuy * a.sellAmt) * b.sellAmt := e3
          exact Nat.lt_of_mul_lt_mul_right hchain
      | inr h2 =>
          apply candLe_of_lt
          have k1 : (a.minBuy * b.sellAmt) * c.sellAmt <
              (b.minBuy * a.sellAmt) * c.sellAmt :=
            (Nat.mul_lt_mul_right hc).mpr h1
          have k2 : (b.minBuy * c.sellAmt) * a.sellAmt =
              (c.minBuy * b.sellAmt) * a.sellAmt := by
            rw [h2.1]
          have hchain : (a.minBuy * c.sellAmt) * b.sellAmt <
              (c.minBuy * a.sellAmt) * b.sellAmt := by
            calc (a.minBuy * c.sellAmt) * b.sellAmt
                = (a.minBuy * b.sellAmt) * c.sellAmt := e2.symm
              _ < (b.minBuy * a.sellAmt) * c.sellAmt := k1
              _ = (b.minBuy * c.sellAmt) * a.sellAmt := e1
              _ = (c.minBuy * b.sellAmt) * a.sellAmt := k2
              _ = (c.minBuy * a.sellAmt) * b.sellAmt := e3
          exact Nat.lt_of_mul_lt_mul_right hchain
  | inr h1 =>
      cases candLe_facts hbc with
      | inl h2 =>
          apply candLe_of_lt
          have k1 : (a.minBuy * b.sellAmt) * c.sellAmt =
              (b.minBuy * a.sellAmt) * c.sellAmt := by
            rw [h1.1]
          have k2 : (b.minBuy * c.sellAmt) * a.sellAmt <
              (c.minBuy * b.sellAmt) * a.sellAmt :=
            (Nat.mul_lt_mul_right ha).mpr h2
          have hchain : (a.minBuy * c.sellAmt) * b.sellAmt <
              (c.minBuy * a.sellAmt) * b.sellAmt := by
            calc (a.minBuy * c.sellAmt) * b.sellAmt
                = (a.minBuy * b.sellAmt) * c.sellAmt := e2.symm
              _ = (b.minBuy * a.sellAmt) * c.sellAmt := k1
              _ = (b.minBuy * c.sellAmt) * a.sellAmt := e1
              _ < (c.minBuy * b.sellAmt) * a.sellAmt := k2
              _ = (c.minBuy * a.sellAmt) * b.sellAmt := e3
          exact Nat.lt_of_mul_lt_mul_right hchain
      | inr h2 =>
          apply candLe_of_eq_seq _ (Nat.le_trans h1.2 h2.2)
          have k1 : (a.minBuy * b.sellAmt) * c.sellAmt =
              (b.minBuy * a.sellAmt) * c.sellAmt := by
            rw [h1.1]
          have k2 : (b.minBuy * c.sellAmt) * a.sellAmt =
              (c.minBuy * b.sellAmt) * a.sellAmt := by
            rw [h2.1]
          have hchain : (a.minBuy * c.sellAmt) * b.sellAmt =
              (c.minBuy * a.sellAmt) * b.sellAmt := by
            calc (a.minBuy * c.sellAmt) * b.sellAmt
                = (a.minBuy * b.sellAmt) * c.sellAmt := e2.symm
              _ = (b.minBuy * a.sellAmt) * c.sellAmt := k1
              _ = (b.minBuy * c.sellAmt) * a.sellAmt := e1
              _ = (c.minBuy * b.sellAmt) * a.sellAmt := k2
              _ = (c.minBuy * a.sellAmt) * b.sellAmt := e3
          exact Nat.le_antisymm
            (Nat.le_of_mul_le_mul_right (Nat.le_of_eq hchain) hb)
            (Nat.le_of_mul_le_mul_right (Nat.le_of_eq hchain.symm) hb)
/-- The best (highest-priority) element of a nonempty candidate
    list, by linear scan. -/
def bestOf : Order → List Order → Order
  | x, [] => x
  | x, y :: ys => bestOf (if candLe y x then y else x) ys

theorem bestOf_mem : ∀ (x : Order) (ys : List Order),
    bestOf x ys ∈ x :: ys := by
  intro x ys
  induction ys generalizing x with
  | nil => exact List.mem_cons_self
  | cons y ys ih =>
      cases hc : candLe y x
      · have hm : (if candLe y x then y else x) = x := if_neg (by simp [hc])
        show bestOf (if candLe y x then y else x) ys ∈ x :: y :: ys
        rw [hm]
        rcases List.mem_cons.mp (ih (x := x)) with heq | h
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      · have hm : (if candLe y x then y else x) = y := if_pos hc
        show bestOf (if candLe y x then y else x) ys ∈ x :: y :: ys
        rw [hm]
        rcases List.mem_cons.mp (ih (x := y)) with heq | h
        · rw [heq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- The scan winner has priority over every element scanned. -/
theorem bestOf_le : ∀ (x : Order) (ys : List Order),
    (∀ z ∈ x :: ys, 0 < z.sellAmt) →
    ∀ z ∈ x :: ys, candLe (bestOf x ys) z = true := by
  intro x ys
  induction ys generalizing x with
  | nil =>
      intro _ z hz
      rcases List.mem_cons.mp hz with heq | h
      · rw [heq]; exact candLe_refl _
      · simp at h
  | cons y ys ih =>
      intro hv z hz
      cases hc : candLe y x
      · -- The scan continues with x; y loses to x by totality.
        have hm : (if candLe y x then y else x) = x :=
          if_neg (by simp [hc])
        have hv' : ∀ z ∈ x :: ys, 0 < z.sellAmt := by
          intro w hw
          apply hv
          rcases List.mem_cons.mp hw with heq | h
          · rw [heq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        have hbest := ih (x := x) hv'
        have hbpos : 0 < (bestOf x ys).sellAmt := hv' _ (bestOf_mem x ys)
        show candLe (bestOf (if candLe y x then y else x) ys) z = true
        rw [hm]
        rcases List.mem_cons.mp hz with heq | hz
        · rw [heq]; exact hbest x List.mem_cons_self
        · rcases List.mem_cons.mp hz with heq | hz
          · rw [heq]
            have hxy : candLe x y = true := by
              cases candLe_total x y with
              | inl h => exact h
              | inr h => rw [hc] at h; exact Bool.noConfusion h
            exact candLe_trans hbpos (hv _ List.mem_cons_self)
              (hv _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (hbest x List.mem_cons_self) hxy
          · exact hbest z (List.mem_cons_of_mem _ hz)
      · -- The scan continues with y, which beats x.
        have hm : (if candLe y x then y else x) = y := if_pos hc
        have hv' : ∀ z ∈ y :: ys, 0 < z.sellAmt := by
          intro w hw
          apply hv
          rcases List.mem_cons.mp hw with heq | h
          · rw [heq]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        have hbest := ih (x := y) hv'
        have hbpos : 0 < (bestOf y ys).sellAmt := hv' _ (bestOf_mem y ys)
        show candLe (bestOf (if candLe y x then y else x) ys) z = true
        rw [hm]
        rcases List.mem_cons.mp hz with heq | hz
        · rw [heq]
          exact candLe_trans hbpos
            (hv _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (hv _ List.mem_cons_self) (hbest y List.mem_cons_self) hc
        · rcases List.mem_cons.mp hz with heq | hz
          · rw [heq]; exact hbest y List.mem_cons_self
          · exact hbest z (List.mem_cons_of_mem _ hz)
/-- Adjacent-chain sortedness under a Bool relation. -/
def SortedBy (r : Order → Order → Bool) : List Order → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => r a b = true ∧ SortedBy r (b :: t)

/-- Remove the first occurrence of an element (by full equality). -/
def eraseFirst : List Order → Order → List Order
  | [], _ => []
  | x :: xs, a => if a = x then xs else x :: eraseFirst xs a

theorem mem_of_mem_eraseFirst {z a : Order} {l : List Order}
    (h : z ∈ eraseFirst l a) : z ∈ l := by
  induction l with
  | nil => simp [eraseFirst] at h
  | cons x xs ih =>
      unfold eraseFirst at h
      by_cases hax : a = x
      · rw [if_pos hax] at h
        exact List.mem_cons_of_mem _ h
      · rw [if_neg hax] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)

theorem perm_cons_eraseFirst : ∀ {l : List Order} {a : Order},
    a ∈ l → List.Perm (a :: eraseFirst l a) l := by
  intro l a
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
      intro h
      by_cases hax : a = x
      · subst hax
        have her : eraseFirst (a :: xs) a = xs := if_pos rfl
        rw [her]
      · have hmem : a ∈ xs := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h' hax
          · exact h'
        have hih := ih hmem
        have her : eraseFirst (x :: xs) a = x :: eraseFirst xs a := by
          simp only [eraseFirst]
          rw [if_neg hax]
        rw [her]
        exact (List.Perm.swap x a (eraseFirst xs a)).trans
          (List.Perm.cons x hih)

/-- Selection sort by the priority key, with fuel = list length. -/
def sortCandsF : Nat → List Order → List Order
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs =>
      bestOf x xs :: sortCandsF n (eraseFirst (x :: xs) (bestOf x xs))

/-- The sorted list is a permutation of the input. -/
theorem sortCandsF_perm : ∀ (n : Nat) (l : List Order),
    l.length ≤ n → List.Perm (sortCandsF n l) l := by
  intro n
  induction n with
  | zero =>
      intro l hl
      cases l with
      | nil => exact List.Perm.refl _
      | cons x xs => simp at hl
  | succ n ih =>
      intro l hl
      cases l with
      | nil => exact List.Perm.refl _
      | cons x xs =>
          have hbmem := bestOf_mem x xs
          have hperm := perm_cons_eraseFirst hbmem
          have hlen : (eraseFirst (x :: xs) (bestOf x xs)).length =
              (x :: xs).length - 1 := by
            have h2 := hperm.length_eq
            simp only [List.length_cons] at h2 ⊢
            omega
          have hih := ih (eraseFirst (x :: xs) (bestOf x xs)) (by omega)
          show List.Perm (bestOf x xs :: sortCandsF n
            (eraseFirst (x :: xs) (bestOf x xs))) (x :: xs)
          exact (List.Perm.cons _ hih).trans hperm

/-- … and it is sorted by the priority key. -/
theorem sortCandsF_sorted : ∀ (n : Nat) (l : List Order),
    l.length ≤ n → (∀ z ∈ l, 0 < z.sellAmt) →
    SortedBy candLe (sortCandsF n l) := by
  intro n
  induction n with
  | zero =>
      intro l _ _
      trivial
  | succ n ih =>
      intro l hl hv
      cases l with
      | nil => trivial
      | cons x xs =>
          have hbmem := bestOf_mem x xs
          have hperm0 := perm_cons_eraseFirst hbmem
          have hlen : (eraseFirst (x :: xs) (bestOf x xs)).length =
              (x :: xs).length - 1 := by
            have h2 := hperm0.length_eq
            simp only [List.length_cons] at h2 ⊢
            omega
          have hv' : ∀ z ∈ eraseFirst (x :: xs) (bestOf x xs),
              0 < z.sellAmt :=
            fun z hz => hv z (mem_of_mem_eraseFirst hz)
          have hih := ih _ (by omega) hv'
          have hperm := sortCandsF_perm n (eraseFirst (x :: xs) (bestOf x xs)) (by omega)
          cases htail : sortCandsF n (eraseFirst (x :: xs) (bestOf x xs)) with
          | nil =>
              show SortedBy candLe (bestOf x xs ::
                sortCandsF n (eraseFirst (x :: xs) (bestOf x xs)))
              rw [htail]
              trivial
          | cons b' t =>
              show SortedBy candLe (bestOf x xs ::
                sortCandsF n (eraseFirst (x :: xs) (bestOf x xs)))
              rw [htail] at hih ⊢
              refine ⟨?_, hih⟩
              have hb' : b' ∈ (x :: xs) := by
                have h1 : b' ∈ sortCandsF n
                    (eraseFirst (x :: xs) (bestOf x xs)) := by
                  rw [htail]
                  exact List.mem_cons_self
                have h2 : b' ∈ eraseFirst (x :: xs) (bestOf x xs) :=
                  (List.Perm.mem_iff hperm).mp h1
                exact mem_of_mem_eraseFirst h2
              exact bestOf_le x xs hv b' hb'

/-- Sort a candidate list into price-time priority order. -/
def sortCands (l : List Order) : List Order := sortCandsF l.length l

theorem sortCands_perm (l : List Order) : List.Perm (sortCands l) l :=
  sortCandsF_perm l.length l (Nat.le_refl _)

theorem sortCands_sorted {l : List Order}
    (hv : ∀ z ∈ l, 0 < z.sellAmt) : SortedBy candLe (sortCands l) :=
  sortCandsF_sorted l.length l (Nat.le_refl _) hv

/-! ## Submission: commit, propose, settle -/

/-- Settle a list of proposed fills in order. Each proposal is
    re-verified against the CURRENT state by `settle`; a stale or
    invalid proposal is skipped, never forced. -/
def applyFills (st : State) (now : Nat) : List Fill → State
  | [] => st
  | f :: fs => applyFills (match settle st f.sellId f.buyId f.baseQty
      f.quoteQty now with
      | some st' => st' | none => st) now fs

theorem applyFills_conservation (now : Nat) : ∀ (fs : List Fill)
    (st : State), totalBase (applyFills st now fs) = totalBase st ∧
    totalQuote (applyFills st now fs) = totalQuote st := by
  intro fs
  induction fs with
  | nil => intro st; exact ⟨rfl, rfl⟩
  | cons f fs ih =>
      intro st
      unfold applyFills
      cases hs : settle st f.sellId f.buyId f.baseQty f.quoteQty now with
      | none =>
          show (totalBase (applyFills st now fs) = totalBase st ∧
            totalQuote (applyFills st now fs) = totalQuote st)
          exact ih st
      | some st' =>
          have hc := settle_conservation hs
          have hr := ih st'
          show (totalBase (applyFills st' now fs) = totalBase st ∧
            totalQuote (applyFills st' now fs) = totalQuote st)
          exact ⟨hr.1.trans hc.1, hr.2.trans hc.2⟩

theorem applyFills_invariant (now : Nat) : ∀ (fs : List Fill)
    (st : State), (∀ o ∈ st.book, orderInvariant o) →
    ∀ o ∈ (applyFills st now fs).book, orderInvariant o := by
  intro fs
  induction fs with
  | nil => intro st h o ho; exact h o ho
  | cons f fs ih =>
      intro st h o ho
      unfold applyFills at ho
      cases hs : settle st f.sellId f.buyId f.baseQty f.quoteQty now with
      | none =>
          rw [hs] at ho
          exact ih st h o ho
      | some st' =>
          rw [hs] at ho
          exact ih st' (settle_invariant h hs) o ho

/-- Submit an order — the model's full commit → match → settle
    path: commit (escrowing the sell amount), sort the resting
    opposite side into price-time priority order, run the matching
    pass to PROPOSE fills, then settle each proposal under full
    re-verification. -/
def submitOrder (st : State) (o : Order) (salt : ByteArray) (now : Nat) :
    Option State :=
  match commitOrder st o salt now with
  | none => none
  | some st₁ =>
      let o₁ : Order := { o with seq := st.nextSeq, filledSell := 0, filledBuy := 0 }
      let cands := sortCands (st₁.book.filter
        (fun x => x.side ≠ o.side && x.id ≠ o.id))
      let (_, _, fs) := matchList now o₁ cands
      some (applyFills st₁ now fs)

theorem submitOrder_conservation {st : State} {o : Order}
    {salt : ByteArray} {now : Nat} {st' : State}
    (h : submitOrder st o salt now = some st') :
    totalBase st' = totalBase st ∧ totalQuote st' = totalQuote st := by
  unfold submitOrder at h
  cases hc : commitOrder st o salt now with
  | none =>
      simp only [hc] at h
      cases h
  | some st₁ =>
      simp only [hc, Option.some.injEq] at h
      subst h
      have h1 := commitOrder_conservation hc
      exact ⟨(applyFills_conservation now _ st₁).1.trans h1.1,
        (applyFills_conservation now _ st₁).2.trans h1.2⟩

/-! ## Demo driver

    A worked scenario in the other PoCs' style: five orders from
    five users, two crossing buys, one partial rest, one cancel,
    then the settlement gate's rejection cases on a dust pair, then
    bounded sweeps whose checks are the executable forms of
    `matchStep_spec` and `settle_conservation`. -/

/-- An order with the demo expiry (1000) and zero fills/sequence. -/
def demoOrder (id user : Nat) (side : Side) (sellAmt minBuy : Nat) :
    Order :=
  ⟨id, user, side, sellAmt, minBuy, 1000, 0, 0, 0⟩

/-- Submit, keeping the state unchanged if the submission is
    rejected. (The balance checks below catch any unexpected
    rejection: the expected balances then fail to materialize.) -/
def submitOr (st : State) (o : Order) (salt : ByteArray) (now : Nat) :
    State :=
  match submitOrder st o salt now with
  | some st' => st'
  | none => st

/-- Cancel, keeping the state unchanged if the cancel is rejected. -/
def cancelOr (st : State) (id caller : Nat) : State :=
  match cancelOrder st id caller with
  | some st' => st'
  | none => st

/-- One matching-sweep case: the proposed fill (if any) is positive,
    bounded by both sides' remainings, and exhausts at least one
    side — the executable form of `matchStep_spec`. -/
def sweepStepOk (inc c : Order) : Bool :=
  match matchStep 100 inc c with
  | (_, _, some f) =>
      0 < f.baseQty && f.baseQty ≤ remainingBase inc &&
      f.baseQty ≤ remainingBase c &&
      (f.baseQty = remainingBase inc || f.baseQty = remainingBase c)
  | (_, _, none) => true

/-- One settlement-sweep case: commit a pair in a fresh state,
    propose the matcher's fill, and settle it — either the gate
    rejects the proposal (it is skipped, by design) or the
    settlement conserves both totals, the executable form of
    `settle_conservation`. -/
def sweepSettleOk (s b : Order) (ss bs : ByteArray) : Bool :=
  let st0 : State := ⟨[], [], [], [(s.user, 100)], [(b.user, 10000)],
    [], 0⟩
  match commitOrder st0 s ss 100 with
  | none => true
  | some st1 =>
    match commitOrder st1 b bs 100 with
    | none => true
    | some st2 =>
      let f := matchFill b s
      match settle st2 f.sellId f.buyId f.baseQty f.quoteQty 100 with
      | none => true
      | some st3 =>
        totalBase st3 = totalBase st2 && totalQuote st3 = totalQuote st2

/-- Demo + test driver. Lives under the namespace (not as the root
    `main`) so modules importing `Poc.DarkPool` can own their own
    entry point; the `poc-darkpool` exe root is the thin wrapper
    `Poc.DarkPoolExe`. -/
def demoMain : IO Unit := do
  IO.println "== Poc.DarkPool demo: hash-committed orders, off-chain matching, verified settlement =="
  IO.println "model of the Dark-Pool-main design: SHA-256 stands in for Poseidon; Lean theorems"
  IO.println "play the verifier's role at model level — no ZK circuit is reproduced."
  let now := 100
  let st0 : State := ⟨[], [], [],
    [(1, 100), (2, 50), (3, 40)], [(4, 6000), (5, 3000)], [], 0⟩
  let o1 := demoOrder 1 1 .sell 100 5000
  let o2 := demoOrder 2 2 .sell 50 2600
  let o3 := demoOrder 3 3 .sell 40 2000
  let o4 := demoOrder 4 4 .buy 6000 100
  let o5 := demoOrder 5 5 .buy 3000 50
  IO.println s!"commit o1 (A sells 100 base, min 5000 quote): the chain sees only the hash"
  IO.println s!"  commitment: {toHex (commitOf o1 "salt-o1".toUTF8)}"
  let st1 := submitOr st0 o1 "salt-o1".toUTF8 now
  let st2 := submitOr st1 o2 "salt-o2".toUTF8 now
  let st3 := submitOr st2 o3 "salt-o3".toUTF8 now
  IO.println "commit o2 (B sells 50 @ min 2600) and o3 (C sells 40 @ min 2000): book rests"
  let st4 := submitOr st3 o4 "salt-o4".toUTF8 now
  IO.println "submit o4 (D buys: 6000 quote for min 100 base): best sell is o1 (rate 50, earliest)"
  IO.println "  fill: 100 base for 5000 quote; o1 done, o4 done, 1000 quote refunded"
  let st5 := submitOr st4 o5 "salt-o5".toUTF8 now
  IO.println "submit o5 (E buys: 3000 quote for min 50 base): o3 (rate 50) before o2 (rate 52)"
  IO.println "  fills: 40 base for 2000 quote (o3 done), then 10 base for 520 quote (o2 partial)"
  IO.println "  o5 done, 480 quote refunded; o2 rests with 40 base still escrowed"
  for r in st5.receipts do
    IO.println s!"  receipt #{r.id}: sell #{r.sellId} -> buy #{r.buyId}: {r.baseQty} base for {r.quoteQty} quote"
  let st6 := cancelOr st5 2 2
  IO.println "cancel o2 by its owner B: the 40 base remainder is refunded"

  -- The settlement gate's rejection cases, on a dust pair whose
  -- buyer-side slippage bound is genuinely tight.
  let d0 : State := ⟨[], [], [], [(6, 3)], [(7, 34)], [], 0⟩
  let o10 := demoOrder 10 6 .sell 3 10
  let o11 := demoOrder 11 7 .buy 34 10
  let d1 := match commitOrder d0 o10 "dust-s".toUTF8 now with
    | some s => s | none => d0
  let d2 := match commitOrder d1 o11 "dust-b".toUTF8 now with
    | some s => s | none => d1
  let badProp := settle d2 10 11 1 4 now
  let good := settle d2 10 11 3 10 now
  let over := settle d2 10 11 4 14 now
  let expired := settle d2 10 11 3 10 2000
  let dBad : State :=
    { d2 with reveals := [(10, "wrong".toUTF8), (11, "dust-b".toUTF8)] }
  let badReveal := settle dBad 10 11 3 10 now
  IO.println "dust pair (sell 3/min 10 vs buy 34/min 10): fill (1, 4) breaks buyer slippage -> rejected;"
  IO.println "  fill (3, 10) is the exact cross -> settles; overfill, expiry, bad reveal -> rejected"

  -- Sweeps.
  let sweepSells : List Order :=
    [1, 2, 3, 5, 8].flatMap (fun a => [1, 4, 9, 10, 25, 40].map
      (fun m => demoOrder 1 6 .sell a m))
  let sweepBuys : List Order :=
    [1, 5, 10, 34, 50].flatMap (fun a => [1, 2, 3, 5, 8].map
      (fun m => demoOrder 2 7 .buy a m))
  let pairs := sweepSells.flatMap (fun s => sweepBuys.map (fun b => (s, b)))
  let stepFails := (pairs.filter (fun (s, b) =>
    !(sweepStepOk b s && sweepStepOk s b))).length
  let settleFails := (pairs.filter (fun (s, b) =>
    !sweepSettleOk s b "sweep-ss".toUTF8 "sweep-bs".toUTF8)).length

  IO.println "== Poc.DarkPool tests =="
  let checks : List (String × Bool) :=
    [ ("commit o1 escrows the sell leg: totals still 190 base / 9000 quote",
        decide (totalBase st1 = 190) && decide (totalQuote st1 = 9000)),
      ("commit o1: A's 100 base leaves the free ledger",
        decide (balOf st1.baseBal 1 = 0)),
      ("o4 fills o1 in full: D receives 100 base",
        decide (balOf st4.baseBal 4 = 100)),
      ("o4 fills o1 in full: A receives 5000 quote",
        decide (balOf st4.quoteBal 1 = 5000)),
      ("o4 close-out refund: D keeps 1000 quote",
        decide (balOf st4.quoteBal 4 = 1000)),
      ("after o4: totals conserved (190 base / 9000 quote)",
        decide (totalBase st4 = 190) && decide (totalQuote st4 = 9000)),
      ("o5 fills o3 then o2 (price-time): E receives 50 base",
        decide (balOf st5.baseBal 5 = 50)),
      ("o5 payouts: C receives 2000 quote, B receives 520 quote",
        decide (balOf st5.quoteBal 3 = 2000)
          && decide (balOf st5.quoteBal 2 = 520)),
      ("o5 close-out refund: E keeps 480 quote",
        decide (balOf st5.quoteBal 5 = 480)),
      ("o2 rests partially filled: 40 base still committed",
        decide ((findOrder st5.book 2).map remainingSell = some 40)),
      ("three settlements, three receipts",
        decide (st5.receipts.length = 3)),
      ("after o5: totals conserved (190 base / 9000 quote)",
        decide (totalBase st5 = 190) && decide (totalQuote st5 = 9000)),
      ("cancel o2: B is refunded the 40 base remainder",
        decide (balOf st6.baseBal 2 = 40)),
      ("cancel o2: order leaves the book; totals still conserved",
        decide (findOrder st6.book 2 = none)
          && decide (totalBase st6 = 190)),
      ("settle gate: a fill breaking buyer slippage is rejected",
        badProp.isNone),
      ("settle gate: the exact cross settles",
        good.isSome),
      ("settle gate: an overfill beyond the commitment is rejected",
        over.isNone),
      ("settle gate: an expired order cannot settle",
        expired.isNone),
      ("settle gate: a reveal that does not open the commitment is rejected",
        badReveal.isNone),
      ("commitment binds the terms: a different minBuy hashes differently",
        decide (bytesEq (commitOf o10 "dust-s".toUTF8)
          (commitOf { o10 with minBuy := 11 } "dust-s".toUTF8) = false)),
      (s!"matching sweep: proposed fills positive, bounded, exhaustive over {pairs.length} pairs, both orientations",
        decide (stepFails = 0)),
      (s!"settlement sweep: every accepted proposal conserves both totals over {pairs.length} pairs",
        decide (settleFails = 0)) ]
  let mut passed := 0
  for (name, ok) in checks do
    IO.println (if ok then s!"PASS {name}" else s!"FAIL {name}")
    if ok then passed := passed + 1
  IO.println s!"SUMMARY: {passed}/{checks.length} checks passed"
  if passed = checks.length then
    IO.println "RESULT: PASS"
  else
    IO.println "RESULT: FAIL"

end Poc.DarkPool
