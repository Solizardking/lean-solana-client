import Poc.Amm
/-
# AmmInvariants — additional implicit invariants of `Poc.Amm`, proved or refuted

Companion to `proofs/INVARIANT-LEDGER.md`. The four theorems already in
`Poc/Amm.lean` (`swap_out_lt_reserve`, `swap_k_nondecreasing`,
`removeLiq_le_reserves`, `addLiq_shares_positive`) are NOT restated here;
this file proves the *other* invariants the code implicitly relies on, and
gives kernel-checked counterexamples for the natural invariants that are
FALSE of this code. All counterexample pools/inputs are concrete and the
statements are checked by `decide` (pure kernel reduction, no axioms
beyond Lean's standard ones).
-/

namespace AmmInvariants

open Poc.Amm

/-! ## PROVED: monotonicity of pricing in the input amount

The router (`Poc.Swap`) binary-searches over `quoteOut`; that is only
sound if the quote is monotone in `amtIn`. Nothing in `Poc/Amm.lean`
states this. It is true, in two steps. -/

/-- The post-fee amount is monotone in the input amount. -/
theorem feeAfter_mono (p : Pool) {a b : Nat} (h : a ≤ b) :
    feeAfter p a ≤ feeAfter p b := by
  unfold feeAfter
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- The pricing curve `a ↦ y·a/(x+a)` is monotone in `a`. -/
theorem curve_mono (x y a b : Nat) (h : a ≤ b) :
    y * a / (x + a) ≤ y * b / (x + b) := by
  rcases Nat.eq_zero_or_pos (x + b) with hb | hb
  · have h0 : a = 0 ∧ b = 0 ∧ x = 0 := by omega
    simp [h0.1, h0.2.1, h0.2.2]
  · apply (Nat.le_div_iff_mul_le hb).mpr
    calc (y * a / (x + a)) * (x + b)
        = (y * a / (x + a)) * (x + a) + (y * a / (x + a)) * (b - a) := by
          rw [← Nat.mul_add]; congr 1; omega
      _ ≤ y * a + y * (b - a) := by
          apply Nat.add_le_add
          · exact Nat.div_mul_le_self _ _
          · apply Nat.mul_le_mul_right
            apply Nat.div_le_of_le_mul
            rw [Nat.mul_comm (x + a) y]
            exact Nat.mul_le_mul_left y (Nat.le_add_left a x)
      _ = y * b := by rw [← Nat.mul_add]; congr 1; omega

/-- **Quotes are monotone in the input**: a larger input never quotes a
    smaller output, for either direction and any fee. -/
theorem quoteOut_mono (p : Pool) (in0 : Bool) {a b : Nat} (h : a ≤ b) :
    quoteOut p in0 a ≤ quoteOut p in0 b := by
  cases in0
  · show p.r0 * feeAfter p a / (p.r1 + feeAfter p a)
      ≤ p.r0 * feeAfter p b / (p.r1 + feeAfter p b)
    exact curve_mono p.r1 p.r0 _ _ (feeAfter_mono p h)
  · show p.r1 * feeAfter p a / (p.r0 + feeAfter p a)
      ≤ p.r1 * feeAfter p b / (p.r0 + feeAfter p b)
    exact curve_mono p.r0 p.r1 _ _ (feeAfter_mono p h)

/-! ## PROVED: swap reserve bookkeeping -/

/-- The input reserve grows by exactly the full `amtIn` (the fee is not
    skimmed off to anywhere else; it stays in the input reserve). -/
theorem swap_input_reserve (p : Pool) (in0 : Bool) (amtIn : Nat) :
    (if in0 then (swap p in0 amtIn).1.r0 else (swap p in0 amtIn).1.r1)
      = (if in0 then p.r0 else p.r1) + amtIn := by
  cases in0 <;> simp [swap]

/-- The output reserve never grows in a swap, and shrinks by exactly the
    quoted output. -/
theorem swap_output_reserve (p : Pool) (in0 : Bool) (amtIn : Nat) :
    (if in0 then (swap p in0 amtIn).1.r1 else (swap p in0 amtIn).1.r0)
      = (if in0 then p.r1 else p.r0) - quoteOut p in0 amtIn := by
  cases in0 <;> simp [swap]

/-- A zero-input swap is the identity and pays zero. -/
theorem swap_zero (p : Pool) (in0 : Bool) :
    swap p in0 0 = (p, 0) := by
  cases in0 <;> simp [swap, quoteOut, feeAfter]

/-! ## PROVED: add-liquidity bookkeeping -/

/-- Both reserves grow by exactly the deposited amounts, in both the
    empty-pool and non-empty-pool branches. -/
theorem addLiq_reserves (p : Pool) (a0 a1 : Nat) :
    (addLiq p a0 a1).1.r0 = p.r0 + a0 ∧ (addLiq p a0 a1).1.r1 = p.r1 + a1 := by
  unfold addLiq
  split <;> exact ⟨rfl, rfl⟩

/-- Total shares never decrease on a deposit (empty branch: the old supply
    is 0; non-empty branch: shares only grow by the minted amount). -/
theorem addLiq_shares_nondecreasing (p : Pool) (a0 a1 : Nat) :
    p.shares ≤ (addLiq p a0 a1).1.shares := by
  unfold addLiq
  split
  · rename_i h; simp [h]
  · exact Nat.le_add_right _ _

/-- `k` is non-decreasing under deposits too: both reserves grow, so the
    product grows. (No value is *created* for the depositor by this alone —
    see the counterexamples below for what deposits can do to others.) -/
theorem addLiq_k_nondecreasing (p : Pool) (a0 a1 : Nat) :
    p.r0 * p.r1 ≤ (addLiq p a0 a1).1.r0 * (addLiq p a0 a1).1.r1 := by
  obtain ⟨h0, h1⟩ := addLiq_reserves p a0 a1
  rw [h0, h1]
  exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-! ## PROVED: remove-liquidity conservation (for ALL `sh`, not only `sh ≤ shares`) -/

/-- Payouts never exceed reserves even when the burn request is clamped
    (`sh > shares`): the source file only proves this for `sh ≤ shares`. -/
theorem removeLiq_le_reserves_all (p : Pool) (sh : Nat) :
    (removeLiq p sh).2.1 ≤ p.r0 ∧ (removeLiq p sh).2.2 ≤ p.r1 := by
  have hs : min sh p.shares ≤ p.shares := Nat.min_le_right _ _
  constructor
  · show min sh p.shares * p.r0 / p.shares ≤ p.r0
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul hs (Nat.le_refl p.r0)
  · show min sh p.shares * p.r1 / p.shares ≤ p.r1
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul hs (Nat.le_refl p.r1)

/-- Exact conservation on withdrawal: payout + remaining reserve = the
    original reserve, for each token. Nothing is created or lost (beyond
    the truncation already inside the payout figure itself). -/
theorem removeLiq_conservation (p : Pool) (sh : Nat) :
    (removeLiq p sh).2.1 + (removeLiq p sh).1.r0 = p.r0
      ∧ (removeLiq p sh).2.2 + (removeLiq p sh).1.r1 = p.r1 := by
  obtain ⟨h0, h1⟩ := removeLiq_le_reserves_all p sh
  have e0 : (removeLiq p sh).2.1 = min sh p.shares * p.r0 / p.shares := rfl
  have e1 : (removeLiq p sh).2.2 = min sh p.shares * p.r1 / p.shares := rfl
  have f0 : (removeLiq p sh).1.r0 = p.r0 - min sh p.shares * p.r0 / p.shares := rfl
  have f1 : (removeLiq p sh).1.r1 = p.r1 - min sh p.shares * p.r1 / p.shares := rfl
  refine ⟨?_, ?_⟩
  · have h0' : min sh p.shares * p.r0 / p.shares ≤ p.r0 := e0 ▸ h0
    rw [e0, f0]; omega
  · have h1' : min sh p.shares * p.r1 / p.shares ≤ p.r1 := e1 ▸ h1
    rw [e1, f1]; omega

/-- Burning the entire supply (with `shares > 0`) drains both reserves
    exactly and leaves zero shares: no dust is stranded. -/
theorem removeLiq_all (p : Pool) (h : 0 < p.shares) :
    (removeLiq p p.shares).2.1 = p.r0 ∧ (removeLiq p p.shares).2.2 = p.r1
      ∧ (removeLiq p p.shares).1.shares = 0 := by
  have hmin : min p.shares p.shares = p.shares := Nat.min_self _
  refine ⟨?_, ?_, ?_⟩ <;> simp only [removeLiq, hmin]
  · exact Nat.mul_div_cancel_left p.r0 h
  · exact Nat.mul_div_cancel_left p.r1 h
  · exact Nat.sub_self _

/-- Burning zero shares pays zero and changes nothing. -/
theorem removeLiq_zero (p : Pool) : removeLiq p 0 = (p, 0, 0) := by
  simp [removeLiq]

/-! ## COUNTEREXAMPLES: natural invariants that are FALSE of this code -/

/-- **FALSE: "a positive input into a positive pool pays a positive output."**
    With `feeBps = 10001 > 10000` the Nat subtraction `10000 - feeBps`
    truncates to 0, so nothing is priced in: the trader pays 10 in and
    receives 0 out, while the input reserve still absorbs the full 10.
    The pool keeps the money; the swapper gets nothing. -/
theorem counterexample_fee_over_10000 (p : Pool) (h : p = ⟨100, 100, 100, 10001⟩) :
    quoteOut p true 10 = 0 ∧ (swap p true 10).2 = 0 ∧ (swap p true 10).1.r0 = 110 := by
  subst h; decide

/-- **FALSE: the same claim at a normal fee, for dust inputs.**
    1 unit into a 1000/1000 pool at 30 bps: `feeAfter = 1·9970/10000 = 0`,
    so the output is 0. A positive input can legitimately quote zero. -/
theorem counterexample_dust_input_zero_output :
    quoteOut (⟨1000, 1000, 1000, 30⟩ : Pool) true 1 = 0 := by decide

/-- **FALSE: "depositing positive amounts of both tokens always mints
    positive shares."** On a non-empty pool the min-proportional rule
    truncates: depositing 1/1 into a 1000/1000 pool with only 10 shares
    outstanding mints `min (1·10/1000) (1·10/1000) = 0` shares — yet both
    reserves still absorb the deposit in full (a pure donation to LPs).
    The source file's positivity theorem covers only the empty pool. -/
theorem counterexample_small_deposit_mints_zero :
    (addLiq (⟨1000, 1000, 10, 30⟩ : Pool) 1 1).2 = 0
      ∧ (addLiq (⟨1000, 1000, 10, 30⟩ : Pool) 1 1).1.r0 = 1001 := by decide

/-- Helper: `√(100·100) = 100`, from the two core bounds on `Nat.sqrt`. -/
theorem sqrt_100_mul_100 : Nat.sqrt (100 * 100) = 100 := by
  apply Nat.le_antisymm
  · rcases Nat.lt_or_ge (Nat.sqrt (100 * 100)) 101 with h | h
    · omega
    · have h1 : 101 * 101 ≤ Nat.sqrt (100 * 100) * Nat.sqrt (100 * 100) :=
        Nat.mul_le_mul h h
      have h2 := Nat.sqrt_le (100 * 100)
      omega
  · rcases Nat.lt_or_ge (Nat.sqrt (100 * 100)) 100 with h | h
    · exfalso
      have hle : Nat.sqrt (100 * 100) + 1 ≤ 100 := by omega
      have h1 : (Nat.sqrt (100 * 100) + 1) * (Nat.sqrt (100 * 100) + 1) ≤ 100 * 100 :=
        Nat.mul_le_mul hle hle
      have h2 : 100 * 100 < (Nat.sqrt (100 * 100) + 1) * (Nat.sqrt (100 * 100) + 1) :=
        Nat.lt_succ_sqrt (100 * 100)
      omega
    · exact h

theorem counterexample_first_deposit_ignores_reserves :
    (addLiq (⟨10000, 10000, 0, 30⟩ : Pool) 100 100).2 = 100
      ∧ (addLiq (⟨10000, 10000, 0, 30⟩ : Pool) 100 100).1.r0 = 10100 := by
  refine ⟨?_, by decide⟩
  show Nat.sqrt (100 * 100) = 100
  exact sqrt_100_mul_100

/-- **FALSE: "k is conserved (equal) across a swap"** — with a fee, `k`
    *strictly* grows: the flagship theorem's `≤` cannot be strengthened
    to `=`. Concrete: 10000 into a 1M/1M pool at 30 bps. -/
theorem counterexample_k_not_conserved :
    (⟨1000000, 1000000, 1000000, 30⟩ : Pool).r0 * (⟨1000000, 1000000, 1000000, 30⟩ : Pool).r1
      < (swap (⟨1000000, 1000000, 1000000, 30⟩ : Pool) true 10000).1.r0
        * (swap (⟨1000000, 1000000, 1000000, 30⟩ : Pool) true 10000).1.r1 := by decide

/-- **FALSE: "burning half the shares returns half of each reserve."**
    Truncation: burning 1 of 2 shares against a reserve of 3 pays
    `1·3/2 = 1`, and `2·1 = 2 < 3` — the burner gets strictly less than
    the exact pro-rata half; the missing unit stays in the pool. -/
theorem counterexample_removeLiq_truncation :
    (removeLiq (⟨3, 3, 2, 0⟩ : Pool) 1).2.1 = 1
      ∧ 2 * (removeLiq (⟨3, 3, 2, 0⟩ : Pool) 1).2.1 < 3 := by decide

/-- **FALSE: "addLiq preserves the pool's price ratio."** Depositing
    off-ratio (500000/250000 into 1M/1M) moves the ratio; the
    cross-multiplied equality that would express ratio preservation
    fails concretely. -/
theorem counterexample_addLiq_moves_ratio :
    ¬ ((addLiq (⟨1000000, 1000000, 1000000, 30⟩ : Pool) 500000 250000).1.r0 * 1000000
        = (addLiq (⟨1000000, 1000000, 1000000, 30⟩ : Pool) 500000 250000).1.r1 * 1000000) := by
  decide

end AmmInvariants
