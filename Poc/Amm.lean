/-!
# Poc.Amm — constant-product AMM (x · y = k) in pure Lean 4

A single-pool, two-token constant-product automated market maker, modelled
entirely in `Nat` arithmetic the way an on-chain program would compute it
(fixed-point-free, integer division truncating toward zero).

## Model

A `Pool` holds reserves `r0` / `r1`, a total LP-share supply `shares`, and a
swap fee `feeBps` in basis points (30 = 0.30%).

* **Fee rule.** The fee is taken on the *input*: only
  `amtInAfterFee = amtIn * (10000 - feeBps) / 10000` of an input participates
  in the constant-product pricing; the *full* `amtIn` is added to the input
  reserve, so the withheld fee stays in the pool and accrues to LPs (this is
  exactly why `k` grows on every swap — see the flagship theorem below).
  If `feeBps > 10000` the Nat subtraction truncates to 0 and nothing is
  priced in (output 0); the theorems below hold for every `feeBps`.
* **Quote (exact-in).** `out = rOut * amtInAfterFee / (rIn + amtInAfterFee)`,
  Nat division.
* **First deposit.** `addLiq` on an empty pool (`shares = 0`) mints
  `Nat.sqrt (a0 * a1)` shares (the geometric-mean rule, as in Uniswap v2)
  and sets the initial price from the deposit ratio.
* **Later deposits.** `addLiq` on a non-empty pool mints
  `min (a0 * shares / r0) (a1 * shares / r1)` shares — the min-proportional
  rule, so depositing off-ratio donates the excess to existing LPs. Both
  amounts are always added to the reserves in full.
* **Withdrawal.** `removeLiq` burns `min sh shares` shares (asking for more
  than the supply is clamped, never an error) and pays out the pro-rata
  share `sh * r / shares` of each reserve, truncating.

## PROVEN (theorems in this file, checked by `lake build`, no placeholders)

* `swap_out_lt_reserve` — for `amtIn > 0` and both reserves `> 0`,
  `quoteOut < rOut`: a swap can never drain the output reserve.
* `swap_k_nondecreasing` — **the flagship, proven in full generality** for
  every pool, direction, input and fee: after a swap,
  `r0' * r1' ≥ r0 * r1`. Fees and rounding only ever grow `k`.
* `removeLiq_le_reserves` — removing `sh ≤ shares` shares returns
  `a0 ≤ r0` and `a1 ≤ r1`.
* `addLiq_shares_positive` — depositing positive amounts of both tokens
  into an empty pool mints a positive number of shares.

## Property-tested (runtime sweeps in `main`, PASS/FAIL lines)

The same `k`-nondecreasing and `out < reserve` properties are additionally
swept over a grid of small pools / fees / inputs at runtime, as an
executable cross-check of the theorems, plus exact-value scenario checks
(quotes, share minting, pro-rata withdrawal).

## Limitations

Single pool, two tokens, no price oracle, no slippage/deadline parameters,
no minimum-liquidity lock on first deposit. Nat rounding dust (division
remainders, the sqrt truncation on first deposit) stays in the pool, which
is precisely what makes `k` non-decreasing rather than merely conserved.
-/

namespace Poc.Amm

structure Pool where
  r0 : Nat        -- reserve token0
  r1 : Nat        -- reserve token1
  shares : Nat    -- total LP shares
  feeBps : Nat    -- swap fee in basis points, e.g. 30 = 0.30%
deriving Repr, DecidableEq

/-- The part of an input that participates in pricing, after the input fee:
    `amtIn * (10000 - feeBps) / 10000`. -/
def feeAfter (p : Pool) (amtIn : Nat) : Nat :=
  amtIn * (10000 - p.feeBps) / 10000

/-- Exact-in quote: if `in0`, `amtIn` of token0 in, token1 out (and vice
    versa). `out = rOut * amtInAfterFee / (rIn + amtInAfterFee)`. -/
def quoteOut (p : Pool) (in0 : Bool) (amtIn : Nat) : Nat :=
  if in0 then
    p.r1 * feeAfter p amtIn / (p.r0 + feeAfter p amtIn)
  else
    p.r0 * feeAfter p amtIn / (p.r1 + feeAfter p amtIn)

/-- Swap `amtIn` of the input token; returns the new pool and the amount
    out. The full `amtIn` joins the input reserve (fee accrues to LPs);
    only the post-fee part is priced. -/
def swap (p : Pool) (in0 : Bool) (amtIn : Nat) : Pool × Nat :=
  let out := quoteOut p in0 amtIn
  if in0 then
    ({ p with r0 := p.r0 + amtIn, r1 := p.r1 - out }, out)
  else
    ({ p with r1 := p.r1 + amtIn, r0 := p.r0 - out }, out)

/-- Add liquidity. Empty pool (`shares = 0`): mints `Nat.sqrt (a0 * a1)`.
    Non-empty pool: mints min-proportional shares
    `min (a0 * shares / r0) (a1 * shares / r1)`. -/
def addLiq (p : Pool) (a0 a1 : Nat) : Pool × Nat :=
  if p.shares = 0 then
    let m := Nat.sqrt (a0 * a1)
    ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := m }, m)
  else
    let m := min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
    ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m }, m)

/-- Remove liquidity: burns `min sh shares` shares and pays the pro-rata
    share of each reserve. -/
def removeLiq (p : Pool) (sh : Nat) : Pool × Nat × Nat :=
  let s := min sh p.shares
  let a0 := s * p.r0 / p.shares
  let a1 := s * p.r1 / p.shares
  ({ p with r0 := p.r0 - a0, r1 := p.r1 - a1, shares := p.shares - s }, a0, a1)

/-! ## Theorems -/

/-- The post-fee input never exceeds the input: the fee factor
    `10000 - feeBps` is at most `10000`. -/
theorem feeAfter_le (p : Pool) (amtIn : Nat) : feeAfter p amtIn ≤ amtIn := by
  unfold feeAfter
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm 10000 amtIn]
  exact Nat.mul_le_mul_left amtIn (Nat.sub_le 10000 p.feeBps)

/-- A quote never exceeds the output reserve (no positivity needed:
    division by a zero denominator is 0 in Nat). -/
theorem quoteOut_le (p : Pool) (in0 : Bool) (amtIn : Nat) :
    quoteOut p in0 amtIn ≤ (if in0 then p.r1 else p.r0) := by
  cases in0
  · show p.r0 * feeAfter p amtIn / (p.r1 + feeAfter p amtIn) ≤ p.r0
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (p.r1 + feeAfter p amtIn) p.r0, Nat.mul_add]
    exact Nat.le_add_left _ _
  · show p.r1 * feeAfter p amtIn / (p.r0 + feeAfter p amtIn) ≤ p.r1
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (p.r0 + feeAfter p amtIn) p.r1, Nat.mul_add]
    exact Nat.le_add_left _ _

/-- **Theorem 1.** For `amtIn > 0` and both reserves positive, a quote is
    strictly less than the output reserve: a swap can never drain the pool. -/
theorem swap_out_lt_reserve (p : Pool) (in0 : Bool) (amtIn : Nat)
    (_hAmt : 0 < amtIn) (h0 : 0 < p.r0) (h1 : 0 < p.r1) :
    quoteOut p in0 amtIn < (if in0 then p.r1 else p.r0) := by
  cases in0
  · show p.r0 * feeAfter p amtIn / (p.r1 + feeAfter p amtIn) < p.r0
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p.r1 + feeAfter p amtIn)).mpr
    rw [Nat.mul_add]
    have hpos : 0 < p.r0 * p.r1 := Nat.mul_pos h0 h1
    omega
  · show p.r1 * feeAfter p amtIn / (p.r0 + feeAfter p amtIn) < p.r1
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p.r0 + feeAfter p amtIn)).mpr
    rw [Nat.mul_add]
    have hpos : 0 < p.r1 * p.r0 := Nat.mul_pos h1 h0
    omega

/-- The core inequality behind the flagship theorem, for one direction:
    pricing `a ≤ amtIn` post-fee units against reserves `x, y` and paying
    out `y * a / (x + a)` grows the product. -/
private theorem k_grows_aux (x y amtIn a o : Nat)
    (ha : a ≤ amtIn)
    (hdiv : o * (x + a) ≤ y * a)
    (_ho : o ≤ y) :
    x * y ≤ (x + amtIn) * (y - o) := by
  have hcore : x * y ≤ (x + a) * (y - o) := by
    rw [Nat.mul_sub_left_distrib, Nat.add_mul]
    have h1 : (x + a) * o ≤ a * y := by
      calc (x + a) * o = o * (x + a) := Nat.mul_comm _ _
        _ ≤ y * a := hdiv
        _ = a * y := Nat.mul_comm _ _
    omega
  exact Nat.le_trans hcore
    (Nat.mul_le_mul (Nat.add_le_add_left ha x) (Nat.le_refl (y - o)))

/-- **Theorem 2 (flagship).** After any swap — any pool, either direction,
    any input, any fee — the constant product does not decrease:
    `r0' * r1' ≥ r0 * r1`. Fees and rounding only grow `k`. -/
theorem swap_k_nondecreasing (p : Pool) (in0 : Bool) (amtIn : Nat) :
    p.r0 * p.r1 ≤ (swap p in0 amtIn).1.r0 * (swap p in0 amtIn).1.r1 := by
  cases in0
  · show p.r0 * p.r1 ≤ (p.r0 - quoteOut p false amtIn) * (p.r1 + amtIn)
    have h := k_grows_aux p.r1 p.r0 amtIn (feeAfter p amtIn) (quoteOut p false amtIn)
      (feeAfter_le p amtIn)
      (Nat.div_mul_le_self _ _)
      (quoteOut_le p false amtIn)
    rwa [Nat.mul_comm p.r0 p.r1,
      Nat.mul_comm (p.r0 - quoteOut p false amtIn) (p.r1 + amtIn)]
  · show p.r0 * p.r1 ≤ (p.r0 + amtIn) * (p.r1 - quoteOut p true amtIn)
    exact k_grows_aux p.r0 p.r1 amtIn (feeAfter p amtIn) (quoteOut p true amtIn)
      (feeAfter_le p amtIn)
      (Nat.div_mul_le_self _ _)
      (quoteOut_le p true amtIn)

/-- **Theorem 3.** Removing `sh ≤ shares` shares returns at most the
    reserves: `a0 ≤ r0` and `a1 ≤ r1`. -/
theorem removeLiq_le_reserves (p : Pool) (sh : Nat) (hsh : sh ≤ p.shares) :
    (removeLiq p sh).2.1 ≤ p.r0 ∧ (removeLiq p sh).2.2 ≤ p.r1 := by
  have hmin : min sh p.shares = sh := Nat.min_eq_left hsh
  constructor
  · show min sh p.shares * p.r0 / p.shares ≤ p.r0
    rw [hmin]
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul hsh (Nat.le_refl p.r0)
  · show min sh p.shares * p.r1 / p.shares ≤ p.r1
    rw [hmin]
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul hsh (Nat.le_refl p.r1)

/-- **Theorem 4.** Depositing positive amounts of both tokens into an
    empty pool mints a positive number of shares
    (`Nat.sqrt (a0 * a1) > 0` whenever `a0 * a1 > 0`). -/
theorem addLiq_shares_positive (p : Pool) (a0 a1 : Nat)
    (hp : p.shares = 0) (h0 : 0 < a0) (h1 : 0 < a1) :
    0 < (addLiq p a0 a1).2 := by
  have hpos : 0 < a0 * a1 := Nat.mul_pos h0 h1
  have hne : Nat.sqrt (a0 * a1) ≠ 0 := by
    intro hz
    have h := Nat.lt_succ_sqrt (a0 * a1)
    rw [hz] at h
    simp at h
    omega
  simp only [addLiq, hp, ite_true]
  omega

end Poc.Amm

/-! ## Driver: demo scenario + test suite -/

open Poc.Amm

private def showPool (label : String) (p : Pool) : IO Unit :=
  IO.println s!"{label}: r0={p.r0} r1={p.r1} shares={p.shares} feeBps={p.feeBps} k={p.r0 * p.r1}"

/-- Bounded property sweep: for every small pool / fee / input / direction,
    check the two flagship properties (`k` non-decreasing, `out < reserve`)
    as executable booleans. Returns `(casesChecked, failures)`. -/
private def sweep : Nat × Nat :=
  let fees : List Nat := [0, 30, 100, 500, 3000, 10000]
  let cases : List (Nat × Nat × Nat × Nat × Bool) :=
    (List.range 6).flatMap fun r0 =>
    (List.range 6).flatMap fun r1 =>
    fees.flatMap fun fee =>
    (List.range 7).flatMap fun amt =>
    [true, false].map fun in0 =>
    (r0 + 1, r1 + 1, fee, amt, in0)
  let failures := cases.filter fun (r0, r1, fee, amt, in0) =>
    let p : Pool := ⟨r0, r1, 0, fee⟩
    let (p', out) := swap p in0 amt
    !(decide (p.r0 * p.r1 ≤ p'.r0 * p'.r1)
      && decide (out < (if in0 then p.r1 else p.r0)))
  (cases.length, failures.length)

/-- Demo + test driver. Lives under the namespace (not as the root
    `main`) so modules importing `Poc.Amm` — e.g. `Poc.Swap` — can own
    their own entry point; the `poc-amm` exe root is the thin wrapper
    `Poc.AmmExe`. -/
def Poc.Amm.demoMain : IO Unit := do
  IO.println "== Poc.Amm demo: constant-product AMM, 30 bps fee =="
  let empty : Pool := ⟨0, 0, 0, 30⟩
  let (p1, minted1) := addLiq empty 1_000_000 1_000_000
  showPool "create  addLiq 1000000/1000000 (first deposit, sqrt rule)" p1
  IO.println s!"  shares minted: {minted1}"
  let (p2, minted2) := addLiq p1 100_000 100_000
  showPool "add     addLiq 100000/100000 (min-proportional)" p2
  IO.println s!"  shares minted: {minted2}"
  let (p3, out1) := swap p2 true 10_000
  showPool "swap    10000 token0 in" p3
  IO.println s!"  token1 out: {out1}"
  let (p4, out2) := swap p3 false 5_000
  showPool "swap    5000 token1 in" p4
  IO.println s!"  token0 out: {out2}"
  let (p5, out3) := swap p4 true 50_000
  showPool "swap    50000 token0 in" p5
  IO.println s!"  token1 out: {out3}"
  let (p6, back0, back1) := removeLiq p5 100_000
  showPool "remove  burn 100000 shares" p6
  IO.println s!"  token0 back: {back0}, token1 back: {back1}"
  IO.println s!"  k grew {p1.r0 * p1.r1} -> {p5.r0 * p5.r1} over the swaps: fees accrued to LPs"

  IO.println "== Poc.Amm tests =="
  -- Exact-value scenario checks (numbers verified against the spec formulas).
  let demo : Pool := ⟨1_000_000, 1_000_000, 1_000_000, 30⟩
  let (sw1, swOut) := swap demo true 10_000
  let (fdPool, fdMinted) := addLiq (⟨0, 0, 0, 30⟩ : Pool) 10_000 40_000
  let (propPool, propMinted) := addLiq demo 500_000 250_000
  let (rmPool, rm0, rm1) := removeLiq demo 500_000
  let (clampPool, clamp0, clamp1) := removeLiq demo 2_000_000
  let (sweepCases, sweepFails) := sweep
  let checks : List (String × Bool) :=
    [ ("quote: 10000 token0 into 1M/1M @30bps gives exactly 9871 token1",
        decide (quoteOut demo true 10_000 = 9871)),
      ("quote symmetric: 10000 token1 in gives exactly 9871 token0",
        decide (quoteOut demo false 10_000 = 9871)),
      ("quote zero input gives zero output",
        decide (quoteOut demo true 0 = 0)),
      ("quote zero fee: 10000 into 1M/1M @0bps gives exactly 9900",
        decide (quoteOut ({ demo with feeBps := 0 }) true 10_000 = 9900)),
      ("swap matches quote and updates reserves",
        decide (swOut = 9871) && decide (sw1.r0 = 1_010_000) && decide (sw1.r1 = 990_129)),
      ("theorem swap_out_lt_reserve (instance): swap out < output reserve",
        decide (swOut < demo.r1)),
      ("theorem swap_k_nondecreasing (instance): k grows on swap",
        decide (demo.r0 * demo.r1 ≤ sw1.r0 * sw1.r1)),
      ("first deposit: sqrt(10000*40000) = 20000 shares minted",
        decide (fdMinted = 20_000) && decide (fdPool.shares = 20_000)),
      ("theorem addLiq_shares_positive (instance): first-deposit shares > 0",
        decide (0 < fdMinted)),
      ("addLiq min-proportional: 500000/250000 into 1M/1M mints 250000",
        decide (propMinted = 250_000) && decide (propPool.shares = 1_250_000)),
      ("removeLiq half the shares returns half of each reserve",
        decide (rm0 = 500_000) && decide (rm1 = 500_000)
          && decide (rmPool.shares = 500_000)),
      ("theorem removeLiq_le_reserves (instance): payouts ≤ reserves",
        decide (rm0 ≤ demo.r0) && decide (rm1 ≤ demo.r1)),
      ("removeLiq clamps oversize burn to the whole pool, never more",
        decide (clamp0 = demo.r0) && decide (clamp1 = demo.r1)
          && decide (clampPool.shares = 0)),
      (s!"bounded sweep: k non-decreasing and out < reserve over {sweepCases} small cases",
        decide (sweepFails = 0)) ]
  let mut passed := 0
  for (name, ok) in checks do
    IO.println (if ok then s!"PASS {name}" else s!"FAIL {name}")
    if ok then passed := passed + 1
  IO.println s!"SUMMARY: {passed}/{checks.length} checks passed"
  if passed = checks.length then
    IO.println "RESULT: PASS"
  else
    IO.println "RESULT: FAIL"
