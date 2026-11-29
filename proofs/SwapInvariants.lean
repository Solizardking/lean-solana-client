import Poc.Swap
/-
# SwapInvariants — implicit invariants of `Poc.Swap`, proved or refuted

Companion to `proofs/INVARIANT-LEDGER.md`. The router's header makes
three load-bearing claims — exact-in quotes never over-promise (floor),
exact-out quotes never under-charge (ceiling, via binary search over
`quoteOut`), and `bestRoute` picks the best output. The binary search's
soundness rests on `quoteOut` being monotone in the input, which is
proved here (the search-correctness theorem itself is OPEN — see the
ledger). Counterexamples refute the natural strengthenings that are
false of this code.
-/

namespace SwapInvariants

open Poc.Amm Poc.Swap

/-! ## PROVED: `quoteOut` monotonicity (the router's hidden assumption)

Reproved here because `proofs/` files are standalone (not a lake lib):
the same two-step argument as in `proofs/AmmInvariants.lean`. -/

theorem feeAfter_mono (p : Pool) {a b : Nat} (h : a ≤ b) :
    feeAfter p a ≤ feeAfter p b := by
  unfold feeAfter
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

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

theorem quoteOut_mono (p : Pool) (in0 : Bool) {a b : Nat} (h : a ≤ b) :
    quoteOut p in0 a ≤ quoteOut p in0 b := by
  cases in0
  · show p.r0 * feeAfter p a / (p.r1 + feeAfter p a)
      ≤ p.r0 * feeAfter p b / (p.r1 + feeAfter p b)
    exact curve_mono p.r1 p.r0 _ _ (feeAfter_mono p h)
  · show p.r1 * feeAfter p a / (p.r0 + feeAfter p a)
      ≤ p.r1 * feeAfter p b / (p.r0 + feeAfter p b)
    exact curve_mono p.r0 p.r1 _ _ (feeAfter_mono p h)

/-! ## PROVED: exact-in path quoting -/

/-- Exact-in quoting along any path is monotone in the input amount —
    the property that makes the exact-out binary search meaningful. -/
theorem quoteExactIn_mono (path : Path) {a b : Nat} (h : a ≤ b) :
    quoteExactIn path a ≤ quoteExactIn path b := by
  induction path generalizing a b with
  | nil => exact h
  | cons hop rest ih => exact ih (quoteOut_mono hop.pair.pool hop.in0 h)

/-- The empty path is the identity, and a one-hop path is exactly the
    AMM quote (both by definition, recorded so the ledger can cite them). -/
theorem quoteExactIn_nil (amt : Nat) : quoteExactIn [] amt = amt := rfl

theorem quoteExactIn_single (h : Hop) (amt : Nat) :
    quoteExactIn [h] amt = Poc.Amm.quoteOut h.pair.pool h.in0 amt := rfl

/-- Every hop of the demo two-hop route is token-continuous with the
    next: hop 1 outputs B, hop 2 inputs B. -/
theorem twoHop_continuous :
    Hop.outToken { pair := poolAB, in0 := true } = Token.B
      ∧ Hop.inToken { pair := poolBC, in0 := true } = Token.B := by decide

/-! ## PROVED: route scoring and selection -/

/-- Scoring preserves the candidate count. -/
theorem scoreRoutes_length (cs : List (String × Path)) (amt : Nat) :
    (scoreRoutes cs amt).length = cs.length := by
  simp [scoreRoutes]

/-- Every scored route records the input amount it was scored with. -/
theorem scoreRoutes_amtIn (cs : List (String × Path)) (amt : Nat)
    (r : ScoredRoute) (hr : r ∈ scoreRoutes cs amt) : r.amtIn = amt := by
  simp only [scoreRoutes, List.mem_map] at hr
  obtain ⟨⟨_, _⟩, _, rfl⟩ := hr
  rfl

/-- `bestOf` on no routes is `none`; on one route it is that route. -/
theorem bestOf_nil : bestOf [] = none := rfl

theorem bestOf_single (r : ScoredRoute) : bestOf [r] = some r := rfl

/-- Ties keep the earlier route: with two routes whose outputs are not
    strictly increasing, `bestOf` returns the first. -/
theorem bestOf_tie_keeps_first (r1 r2 : ScoredRoute)
    (h : ¬ r2.amtOut > r1.amtOut) : bestOf [r1, r2] = some r1 := by
  simp [bestOf, h]

/-- The fold accumulator's output never decreases: each step keeps the
    larger of the incumbent and the challenger. -/
theorem foldl_amtOut_ge (init : ScoredRoute) (rest : List ScoredRoute) :
    init.amtOut ≤ (rest.foldl
      (fun best r => if r.amtOut > best.amtOut then r else best) init).amtOut := by
  induction rest generalizing init with
  | nil => exact Nat.le_refl _
  | cons r rest ih =>
    simp only [List.foldl_cons]
    apply Nat.le_trans _ (ih (init := if r.amtOut > init.amtOut then r else init))
    by_cases h : r.amtOut > init.amtOut <;> simp [h] <;> omega

/-- The winning route's output is at least the first candidate's output
    (selection never does worse than the head of the list). -/
theorem bestOf_ge_head (r : ScoredRoute) (rest : List ScoredRoute)
    (b : ScoredRoute) (hb : bestOf (r :: rest) = some b) :
    r.amtOut ≤ b.amtOut := by
  simp only [bestOf] at hb
  injection hb with hb
  rw [← hb]
  exact foldl_amtOut_ge r rest

/-- The fold result dominates every route folded into it, and the
    initial route. -/
theorem foldl_amtOut_ge_all (init : ScoredRoute) (rest : List ScoredRoute) :
    init.amtOut ≤ (rest.foldl
      (fun best r => if r.amtOut > best.amtOut then r else best) init).amtOut
    ∧ ∀ x ∈ rest, x.amtOut ≤ (rest.foldl
      (fun best r => if r.amtOut > best.amtOut then r else best) init).amtOut := by
  induction rest generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun x hx => by simp at hx⟩
  | cons r rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (init := if r.amtOut > init.amtOut then r else init)
    refine ⟨Nat.le_trans ?_ h1, ?_⟩
    · by_cases h : r.amtOut > init.amtOut <;> simp [h] <;> omega
    · intro x hx
      cases hx with
      | head => exact Nat.le_trans (by by_cases h : r.amtOut > init.amtOut <;> simp [h] <;> omega) h1
      | tail _ hx' => exact h2 x hx'

/-- **Route selection is genuinely maximal**: the route `bestOf`
    returns has output at least every candidate's output. Together with
    `scoreRoutes_amtIn`, this is the full content of "`bestRoute` picks
    the best route" for exact-in quotes. -/
theorem bestOf_is_max (r : ScoredRoute) (rest : List ScoredRoute)
    (b : ScoredRoute) (hb : bestOf (r :: rest) = some b) :
    ∀ x ∈ (r :: rest), x.amtOut ≤ b.amtOut := by
  simp only [bestOf] at hb
  injection hb with hb
  rw [← hb]
  obtain ⟨h1, h2⟩ := foldl_amtOut_ge_all r rest
  intro x hx
  cases hx with
  | head => exact h1
  | tail _ hx' => exact h2 x hx'

/-! ## PROVED: the guards -/

/-- A swap that is non-zero, in deadline, and meets `minOut` passes and
    returns the quoted output unchanged. -/
theorem checkSwap_ok (q minOut deadline now amtIn : Nat)
    (hAmt : amtIn ≠ 0) (hTime : now ≤ deadline) (hSlip : minOut ≤ q) :
    checkSwap q minOut deadline now amtIn = .ok q := by
  simp [checkSwap, hAmt, show ¬ now > deadline by omega, show ¬ q < minOut by omega]

/-- Each guard fires its own error when its condition is the violated
    one (and the earlier guards pass). -/
theorem checkSwap_zero (q minOut deadline now : Nat) :
    checkSwap q minOut deadline now 0 = .error .ZeroAmount := by
  simp [checkSwap]

theorem checkSwap_expired (q minOut deadline now amtIn : Nat)
    (hAmt : amtIn ≠ 0) (hTime : now > deadline) :
    checkSwap q minOut deadline now amtIn = .error .Expired := by
  simp [checkSwap, hAmt, hTime]

theorem checkSwap_slippage (q minOut deadline now amtIn : Nat)
    (hAmt : amtIn ≠ 0) (hTime : now ≤ deadline) (hSlip : q < minOut) :
    checkSwap q minOut deadline now amtIn = .error .SlippageExceeded := by
  simp [checkSwap, hAmt, show ¬ now > deadline by omega, hSlip]

/-- Boundary: a swap at exactly `now = deadline` is still valid
    (the guard is strict `>`), as the header documents. -/
theorem checkSwap_at_deadline (q deadline amtIn : Nat) (hAmt : amtIn ≠ 0) :
    checkSwap q q deadline deadline amtIn = .ok q :=
  checkSwap_ok q q deadline deadline amtIn hAmt (Nat.le_refl _) (Nat.le_refl _)

/-! ## PROVED: exact-out edge cases -/

/-- Exact-out on the empty path is the identity: the desired output is
    the required input. -/
theorem quoteExactOut_nil (d : Nat) : quoteExactOut [] d = some d := rfl

/-- Asking for zero output on any single hop needs zero input. -/
theorem quoteExactOut_zero (h : Hop) : quoteExactOut [h] 0 = some 0 := by
  simp [quoteExactOut, quoteExactOutRev, quoteInForHop]

/-- Asking for the whole output reserve (or more) from a single hop is
    impossible: `none`, never a fabricated number. -/
theorem quoteExactOut_reserve_impossible (h : Hop) (d : Nat)
    (hd : d ≥ h.reserveOut) (hd0 : d ≠ 0) :
    quoteExactOut [h] d = none := by
  simp [quoteExactOut, quoteExactOutRev, quoteInForHop, hd, hd0]

/-! ## COUNTEREXAMPLES -/

/-- **FALSE: "a quote never exceeds the input amount."** Quotes are in
    the *output token*, whose pool price need not be 1: with reserves
    100 / 10000 and zero fee, 100 in quotes 5000 out. Any caller that
    treats `amtOut ≤ amtIn` as a sanity bound would reject legitimate
    routes (or, inverted, accept bad ones). -/
def skewedHop : Hop :=
  { pair := { token0 := .A, token1 := .B, pool := ⟨100, 10000, 10000, 0⟩ }, in0 := true }

theorem counterexample_quote_exceeds_input :
    quoteExactIn [skewedHop] 100 = 5000 ∧ 5000 > 100 := by decide

/-- **FALSE: "the router only quotes token-continuous paths."**
    `quoteExactIn` never inspects token continuity: the path
    [A→B hop, A→C hop] — whose second hop consumes A, not the B the
    first hop produced — still composes numerically and returns a
    number, exactly the manual composition of the two quotes. A caller
    that forgets to check continuity gets a meaningless quote, not an
    error. -/
def mismatchedPath : Path :=
  [{ pair := poolAB, in0 := true }, { pair := poolACShallow, in0 := true }]

theorem counterexample_mismatched_path_quotes :
    Hop.outToken { pair := poolAB, in0 := true } = Token.B
      ∧ Hop.inToken { pair := poolACShallow, in0 := true } = Token.A
      ∧ quoteExactIn mismatchedPath 1000
          = Poc.Amm.quoteOut poolACShallow.pool true
              (Poc.Amm.quoteOut poolAB.pool true 1000) := by
  exact ⟨by decide, by decide, rfl⟩

end SwapInvariants
