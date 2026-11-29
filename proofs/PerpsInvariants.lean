import Poc.Perps
/-
# PerpsInvariants — implicit invariants of `Poc.Perps`, proved or refuted

Companion to `proofs/INVARIANT-LEDGER.md`. `Poc/Perps.lean` itself proves
only the two side-antisymmetry theorems and flat-price PnL. This file
proves the further invariants the desk's accounting implicitly relies on,
and gives kernel-checked counterexamples (`decide`, concrete fixtures)
for the natural invariants that are FALSE of this code.

Note: `Poc.Perps` has no namespace; its definitions live at the root.
-/

namespace PerpsInvariants

/-! ## PROVED: PnL / margin function invariants -/

/-- Zero notional means zero price PnL at any prices. -/
theorem pricePnl_zero_notional (s : Side) (e m : Int) :
    pricePnl s 0 e m = 0 := by simp [pricePnl]

/-- Zero hours held means zero funding PnL. -/
theorem fundingPnl_zero_hours (s : Side) (f n : Int) :
    fundingPnl s f n 0 = 0 := by simp [fundingPnl]

/-- A zero funding rate means zero funding PnL. -/
theorem fundingPnl_zero_rate (s : Side) (n h : Int) :
    fundingPnl s 0 n h = 0 := by simp [fundingPnl]

/-- Margin at leverage 1 is the full notional. -/
theorem marginOf_one (n : Int) : marginOf n 1 = n := by simp [marginOf]

/-- Margin never exceeds the notional for a non-negative notional at
    leverage ≥ 1 — the bound `openPos`'s free-margin check relies on. -/
theorem marginOf_le (n lev : Int) (hn : 0 ≤ n) (hl : 1 ≤ lev) :
    marginOf n lev ≤ n := by
  unfold marginOf
  apply Int.ediv_le_of_le_mul (by omega)
  calc n = n * 1 := (Int.mul_one n).symm
  _ ≤ n * lev := Int.mul_le_mul_of_nonneg_left hl hn

/-- The displayed long liquidation estimate never exceeds the entry
    (for a non-negative entry at leverage ≥ 1). -/
theorem liqPrice_long_le (e lev : Int) (he : 0 ≤ e) (hl : 1 ≤ lev) :
    liqPrice .long lev e ≤ e := by
  unfold liqPrice
  apply Int.ediv_le_of_le_mul (by omega : (0 : Int) < lev)
  exact Int.mul_le_mul_of_nonneg_left (by omega) he

/-- The displayed short liquidation estimate is never below the entry. -/
theorem liqPrice_short_ge (e lev : Int) (he : 0 ≤ e) (hl : 1 ≤ lev) :
    e ≤ liqPrice .short lev e := by
  unfold liqPrice
  apply (Int.le_ediv_iff_mul_le (by omega : (0 : Int) < lev)).mpr
  exact Int.mul_le_mul_of_nonneg_left (by omega) he

/-! ## PROVED: desk state invariants -/

/-- `tick` with a non-positive hour count is the identity (the clock
    cannot be run backwards through the command boundary). -/
theorem tick_nonpos (d : Desk) (h : Int) (hh : h ≤ 0) : d.tick h = d := by
  simp [Desk.tick, hh]

/-- `tick` with a positive count advances the clock by exactly that. -/
theorem tick_pos (d : Desk) (h : Int) (hh : 0 < h) :
    (d.tick h).clockHours = d.clockHours + h := by
  simp [Desk.tick, show ¬ h ≤ 0 by omega]

/-- The desk clock is monotone under `tick` — this is what guarantees
    `clockHours - openedHour ≥ 0` (non-negative funding hours) for every
    position opened earlier, an invariant `posTotalPnl` silently assumes. -/
theorem tick_clock_mono (d : Desk) (h : Int) :
    d.clockHours ≤ (d.tick h).clockHours := by
  by_cases hh : h ≤ 0
  · rw [tick_nonpos d h hh]; omega
  · rw [tick_pos d h (by omega)]; omega

/-- The empty desk has no margin in use and its full balance free. -/
theorem emptyDesk_free : emptyDesk.freeMargin = startBalanceMicro := by
  simp [Desk.freeMargin, Desk.usedMargin, emptyDesk]

/-- After `setPrice`, looking the symbol up returns exactly the market
    just fed (the newest feed wins over any older entry for the symbol). -/
theorem setPrice_market (d : Desk) (sym : String) (mk f : Int) :
    (d.setPrice sym mk f).market sym
      = some { sym := sym, markMicro := mk, fundingPpmPerHour := f } := by
  simp [Desk.setPrice, Desk.market]

/-- A position whose symbol has no current market contributes zero total
    PnL (it does not crash or invent a price). -/
theorem posTotalPnl_no_market (d : Desk) (p : Position)
    (hm : d.market p.sym = none) : d.posTotalPnl p = 0 := by
  simp [Desk.posTotalPnl, hm]

/-- `openPos` rejects leverage < 1, leaving no position behind (the
    result is an error, for any desk/symbol/notional). -/
theorem openPos_rejects_lev (d : Desk) (sym : String) (side : Side)
    (n lev : Int) (hl : lev < 1) :
    isError (d.openPos sym side n lev) = true := by
  unfold Desk.openPos
  simp only [hl, ite_true]
  rfl

/-- `openPos` rejects a non-positive notional at any valid leverage. -/
theorem openPos_rejects_notional (d : Desk) (sym : String) (side : Side)
    (n lev : Int) (hl : 1 ≤ lev) (hn : n ≤ 0) :
    isError (d.openPos sym side n lev) = true := by
  unfold Desk.openPos
  simp only [show ¬ lev < 1 by omega, ite_false, hn, ite_true]
  rfl

/-! ## PROVED (concrete instances): open/close bookkeeping on the fixture flow

The general `closePos` conservation law is OPEN (see the ledger):
unfolding the `Except` do-notation under its binders defeats the
core-only tactic set tried (`split`/`rw`/`injection` all fail on the
bound match). The concrete flows the desk actually demos are, however,
kernel-checked here by `decide`. -/

/-- The fixture open: $1,000 long at 5x posts exactly $200 of margin,
    and the id counter advances 1 → 2. -/
def openUsedMargin : Int :=
  match fixtureDesk.openPos "SOL" .long 1_000_000_000 5 with
  | .ok (d, _) => d.usedMargin
  | .error _ => -1

def openNextId : Nat :=
  match fixtureDesk.openPos "SOL" .long 1_000_000_000 5 with
  | .ok (d, _) => d.nextId
  | .error _ => 99

theorem fixture_open_bookkeeping :
    openUsedMargin = 200_000_000 ∧ openNextId = 2 := by decide

/-- The fixture close flow (open at $100, mark to $110, close):
    balance grows by exactly the realized total (+$100), `realizedMicro`
    equals that total, and no position remains. -/
def flowDesk : Except String (Desk × Int) :=
  match fixtureDesk.openPos "SOL" .long 1_000_000_000 5 with
  | .error e => .error e
  | .ok (d1, id) => (d1.setPrice "SOL" 110_000_000 10).closePos id

def flowBalance : Int :=
  match flowDesk with | .ok (d, _) => d.balanceMicro | .error _ => 0

def flowRealized : Int :=
  match flowDesk with | .ok (d, _) => d.realizedMicro | .error _ => 0

def flowTotal : Int :=
  match flowDesk with | .ok (_, t) => t | .error _ => 0

def flowOpenPositions : Nat :=
  match flowDesk with | .ok (d, _) => d.positions.length | .error _ => 99

theorem fixture_close_conservation :
    flowTotal = 100_000_000 ∧ flowBalance = startBalanceMicro + flowTotal
      ∧ flowRealized = flowTotal ∧ flowOpenPositions = 0 := by decide

/-! ## COUNTEREXAMPLES -/

/-- **FALSE: "the paper balance can never go negative — isolated margin
    caps the loss at the margin posted."** Nothing enforces liquidation
    and `setPrice` accepts negative marks on an already-open position
    (the mark>0 check happens only in `openPos`). Open a $10,000 long at
    1x (margin = the whole $10,000 balance) at $100, feed mark −$100,
    close: the realized PnL is −$20,000 and the balance is −$10,000.
    The loss is twice the margin posted. -/
def solvencyDesk : Except String (Desk × Int) :=
  match fixtureDesk.openPos "SOL" .long 10_000_000_000 1 with
  | .error e => .error e
  | .ok (d1, id) => (d1.setPrice "SOL" (-100_000_000) 10).closePos id

def solvencyBalance : Int :=
  match solvencyDesk with | .ok (d, _) => d.balanceMicro | .error _ => 0

def solvencyTotal : Int :=
  match solvencyDesk with | .ok (_, t) => t | .error _ => 0

theorem counterexample_balance_goes_negative :
    solvencyTotal = -20_000_000_000 ∧ solvencyBalance = -10_000_000_000 := by
  decide

/-- **FALSE: "a position is closed (liquidated) when the mark crosses
    the estimated liquidation price."** Liquidation is display-only:
    with the fixture long (liq estimate $80), feeding mark $50 leaves
    the position fully closeable by hand at −$500; the desk itself
    takes no action at the crossing. -/
def crashTotal : Int :=
  match fixtureDesk.openPos "SOL" .long 1_000_000_000 5 with
  | .error _ => 0
  | .ok (d1, id) =>
    match (d1.setPrice "SOL" 50_000_000 10).closePos id with
    | .ok (_, t) => t
    | .error _ => 0

theorem counterexample_liquidation_not_enforced :
    liqPrice .long 5 100_000_000 = 80_000_000 ∧ crashTotal = -500_000_000 := by
  decide

/-- **FALSE: "funding PnL is antisymmetric in the funding rate"**
    (the rate analogue of the file's proved side-antisymmetry).
    The rate sits *inside* the floor division, so negating it is not
    negation of the result: at 1 ppm on 1 micro-unit for 1 hour,
    `fundingPnl long (-1) 1 1 = -1 · ((-1)/1000000) = -1 · (-1) = 1`,
    while `- fundingPnl long 1 1 1 = -(−1 · 0) = 0`. A dust funding
    charge appears from nowhere when the rate flips sign. (The file's
    own sign-flip test passes only because its numbers divide exactly.) -/
theorem counterexample_funding_rate_negation :
    fundingPnl .long (-1) 1 1 = 1 ∧ fundingPnl .long 1 1 1 = 0
      ∧ fundingPnl .long (-1) 1 1 ≠ - fundingPnl .long 1 1 1 := by decide

/-- **Degenerate, FALSE as a pricing claim: "price PnL reflects the
    mark move."** At `entry = 0` the formula divides by zero, which in
    Lean `Int` is 0, so PnL is 0 for *any* mark and notional. `openPos`
    keeps this unreachable (it requires a positive mark), but the pure
    function itself silently flattens every move — proved for all
    inputs, not just an instance. -/
theorem pricePnl_entry_zero (s : Side) (n m : Int) :
    pricePnl s n 0 m = 0 := by simp [pricePnl]

/-- **FALSE for the bare function: "margin is non-negative."**
    `marginOf` itself imposes no leverage constraint: at lev −2 a
    positive notional gets margin −50, and at lev 0 the division by
    zero silently yields margin 0. Only `openPos`'s `lev ≥ 1` guard
    keeps these out of the desk. -/
theorem counterexample_marginOf_degenerate :
    marginOf 100 (-2) = -50 ∧ marginOf 100 0 = 0 := by decide

end PerpsInvariants
