import Poc.DarkPool

/-! # Dark Pool — end-to-end invariant corollaries

    Ledger-style companion to `Poc/DarkPool.lean`: the module proves
    the per-step invariants; this file composes them into the
    end-to-end statements the design's honesty claims rest on.
    Kernel-checked with `lake env lean proofs/DarkPoolInvariants.lean`.
    No `sorry`, no `native_decide`.

    Status of the design's core claims:

    - PROVED  settlement conservation, per settle and composed
              (`Poc.DarkPool.settle_conservation`, `settle₂_conservation`
              below, `applyFills_conservation`, `submitOrder_conservation`).
    - PROVED  fills never exceed either side's committed quantity
              (`verifyFill_facts`, `matchList_fills_bounded`).
    - PROVED  price-time priority, in the form the model supports:
              the candidate list is a permutation of the book sorted
              by the priority key (`sortCands_perm`, `sortCands_sorted`),
              the pass walks it in order, each step's fill is bounded
              by both remainings and exhausts one side
              (`matchStep_spec`), and after the pass no still-active
              opposite-side order left in the book crosses a
              still-active incoming order (`matchList_no_skip`,
              composed as `pipeline_no_skip` below).
    - PROVED  a settlement only happens when both stored reveals
              open the stored commitments
              (`Poc.DarkPool.settle_opens`, in the module).
    - PROVED  the commitment ENCODING is injective: orders that
              differ in any committed field have distinct preimages
              (`preimage_inj`, `distinct_terms_distinct_preimage`
              below).
    - ASSUMPTION (not a Lean theorem): that distinct field-sets
              therefore have distinct COMMITMENTS rests on the
              collision resistance of SHA-256. This is the same
              assumption the production design makes about Poseidon;
              it is stated here, not proved.
    - NOT MODELED: the Groth16 circuit of the original design, TEE
              attestation (the TEE is the matcher-environment
              boundary only), and any on-chain program execution.
-/

namespace Poc.DarkPool

/-- **Price-time priority, end to end.** Run the matching pass the
    way `submitOrder` does — candidates are `sortCands book`, the
    book sorted by the priority key (a sell's limit rate ascending,
    ties by sequence; buys symmetrically). If the incoming order is
    still active afterwards, then every still-active opposite-side
    order remaining in the book fails to cross it: the engine never
    leaves a matchable pair unmatched, and because the walk is in
    sorted order, earlier/better orders had first claim on the
    incoming quantity (each step's fill is bounded by, and
    exhausts, the remainings — `matchStep_spec`). -/
theorem pipeline_no_skip {now : Nat} {inc : Order} {book : List Order}
    {inc' : Order} {cs' : List Order} {fs : List Fill}
    (h : matchList now inc (sortCands book) = (inc', cs', fs))
    (hact : active inc' now = true) (c' : Order) (hc' : c' ∈ cs')
    (hside : c'.side ≠ inc'.side) (hc'act : active c' now = true) :
    crossesPair inc' c' = false :=
  matchList_no_skip (sortCands book) inc' cs' fs h hact c' hc' hside
    hc'act

/-- **Commitment binding at the encoding level.** Two orders that
    differ in ANY committed field — id, user, side, sell amount,
    min-buy amount, or expiry — have different commitment
    PREIMAGES under the same salt (contrapositive of
    `preimage_inj`). Turning "different preimages" into "different
    hashes" is exactly the SHA-256 collision-resistance assumption
    recorded in the header — stated, not proved. (The companion
    statement that a successful settlement's reveals open the
    stored commitments is `Poc.DarkPool.settle_opens`, proved in
    the module itself.) -/
theorem distinct_terms_distinct_preimage {o₁ o₂ : Order}
    {salt : ByteArray}
    (h : o₁.id ≠ o₂.id ∨ o₁.user ≠ o₂.user ∨ o₁.side ≠ o₂.side ∨
      o₁.sellAmt ≠ o₂.sellAmt ∨ o₁.minBuy ≠ o₂.minBuy ∨
      o₁.expiresAt ≠ o₂.expiresAt) :
    preimage o₁ salt ≠ preimage o₂ salt := by
  intro hp
  have hf := preimage_inj hp
  rcases h with h | h | h | h | h | h
  · exact h hf.1
  · exact h hf.2.1
  · exact h hf.2.2.1
  · exact h hf.2.2.2.1
  · exact h hf.2.2.2.2.1
  · exact h hf.2.2.2.2.2.1

/-- **Conservation composes.** Two settlements in sequence — the
    second against the state the first produced — still conserve
    both totals end to end. -/
theorem settle₂_conservation {st st₁ st₂ : State}
    {idA idB idC f₁ f₂ f₃ f₄ now : Nat}
    (h₁ : settle st idA idB f₁ f₂ now = some st₁)
    (h₂ : settle st₁ idB idC f₃ f₄ now = some st₂) :
    totalBase st₂ = totalBase st ∧ totalQuote st₂ = totalQuote st :=
  ⟨(settle_conservation h₂).1.trans (settle_conservation h₁).1,
   (settle_conservation h₂).2.trans (settle_conservation h₁).2⟩

end Poc.DarkPool
