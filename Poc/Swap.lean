import Poc.Amm

/-!
# Swap router / quoter — proof of concept (pure Lean 4)

A multi-hop swap **router and quoter** built on top of the constant-product
AMM PoC in `Poc.Amm`. It works over three tokens (A, B, C) and the pools
AB, BC and AC, and provides:

* `quoteExactIn`  — chain `Poc.Amm.quoteOut` hop by hop along a path;
* `quoteExactOut` — walk the path *backwards*, inverting each hop, to find
  the smallest input that yields at least a desired output;
* route selection — score the direct A→C route against the two-hop
  A→B→C route and pick the one with the best exact-in output;
* `checkSwap` — slippage, deadline and zero-amount guards over a quote.

## Scope boundary — quotes and guards only, NO execution

This module never builds, signs, submits or confirms a transaction, and it
never touches a wallet, a key, the network or the wall clock (the current
time is an ordinary parameter to `checkSwap`). A real swap would be a
separate step: the client's transaction layer would take a quote that
passed `checkSwap`, re-read the live pool accounts, and build an *unsigned*
transaction for the user to review and sign in their own wallet. That
layer is out of scope for this PoC; everything here is paper semantics —
unsigned / dry-run only.

## Orientation convention

A raw `Poc.Amm.Pool` is just `(r0, r1, shares, feeBps)`: `r0` is the
reserve of the pool's *first* token and `r1` the reserve of its *second*.
`PairPool` wraps a `Pool` and records which tokens those are
(`token0`, `token1`), so `r0` is always the reserve of `token0` and `r1`
the reserve of `token1`. A `Hop` adds a direction flag `in0`:
`in0 = true` means the hop is fed `token0` (and pays out `token1`);
`in0 = false` means it is fed `token1` (and pays out `token0`). The flag is
passed straight to `Poc.Amm.quoteOut`, whose `in0` argument has exactly
this meaning. Every pool, path and quote in this file follows this one
convention.

## Rounding

* Exact-in quotes inherit the AMM's rounding: outputs round *down*
  (floor), so a quote never over-promises.
* Exact-out quotes round *up* (ceiling): `quoteExactOut` returns the
  smallest input whose exact-in quote is `≥` the desired output, found by
  binary search directly over `Poc.Amm.quoteOut`. The router therefore
  never under-charges for a promised output — see the round-trip test:
  `quoteExactIn path (quoteExactOut path out) ≥ out`.

## Limitations

* Pools are static snapshots passed in as values; nothing re-reads chain
  state, so a quote can be stale the moment it is printed.
* No MEV / sandwich modelling, no price-impact guard beyond the AMM's own
  curve, no partial fills, no route splitting, and only the two candidate
  routes (direct, two-hop) are compared — no general route search.
* Amounts are unbounded `Nat`s; a real client would work in fixed-width
  lamport amounts and check for overflow.
-/

namespace Poc.Swap

open Poc.Amm

/-! ## Tokens, pools and paths -/

/-- The three tokens of this PoC universe. -/
inductive Token where
  | A | B | C
  deriving DecidableEq, Repr, BEq

/-- A `Poc.Amm.Pool` together with the tokens it pairs.
    Invariant (by convention, documented in the header): the wrapped
    pool's `r0` is the reserve of `token0`, `r1` the reserve of `token1`. -/
structure PairPool where
  token0 : Token
  token1 : Token
  pool   : Pool
  deriving Repr

/-- One directed step through a `PairPool`.
    `in0 = true`  : input token is `pair.token0`, output is `pair.token1`.
    `in0 = false` : input token is `pair.token1`, output is `pair.token0`. -/
structure Hop where
  pair : PairPool
  in0  : Bool
  deriving Repr

/-- The token a hop consumes. -/
def Hop.inToken (h : Hop) : Token := if h.in0 then h.pair.token0 else h.pair.token1

/-- The token a hop produces. -/
def Hop.outToken (h : Hop) : Token := if h.in0 then h.pair.token1 else h.pair.token0

/-- The reserve of the token a hop pays out. A hop can never pay out
    this much or more (the constant-product curve only approaches it),
    which is what makes some exact-out requests impossible. -/
def Hop.reserveOut (h : Hop) : Nat := if h.in0 then h.pair.pool.r1 else h.pair.pool.r0

/-- A route is just a list of hops, applied left to right. -/
abbrev Path := List Hop

/-! ## Exact-in quoting -/

/-- Quote an exact input along a path: feed the amount into the first
    hop, take its output as the next hop's input, and so on.
    An empty path is the identity (output = input). -/
def quoteExactIn : Path → Nat → Nat
  | [],       amt => amt
  | hop :: rest, amt =>
      quoteExactIn rest (Poc.Amm.quoteOut hop.pair.pool hop.in0 amt)

/-! ## Exact-out quoting (inverse quotes, ceiling rounding) -/

/-- Grow an upper bound by doubling until its exact-in quote reaches the
    desired output. `fuel` bounds the search (128 doublings is far beyond
    any amount this PoC will ever see). -/
def findHi (p : Pool) (in0 : Bool) (desired hi : Nat) : Nat → Option Nat
  | 0        => none
  | fuel + 1 =>
      if Poc.Amm.quoteOut p in0 hi ≥ desired then some hi
      else findHi p in0 desired (hi * 2) fuel

/-- Binary search for the smallest input in `(lo, hi]` whose exact-in
    quote is `≥ desired`, given `quoteOut lo < desired ≤ quoteOut hi`.
    Searching over `quoteOut` itself — rather than trusting an algebraic
    inverse of the fee formula — keeps the result correct (and minimal)
    whatever rounding the AMM applies internally. -/
def searchMinIn (p : Pool) (in0 : Bool) (desired lo hi : Nat) : Nat → Nat
  | 0        => hi
  | fuel + 1 =>
      if hi ≤ lo + 1 then hi
      else
        let mid := (lo + hi) / 2
        if Poc.Amm.quoteOut p in0 mid ≥ desired then
          searchMinIn p in0 desired lo mid fuel
        else
          searchMinIn p in0 desired mid hi fuel

/-- Smallest input to a single hop that yields at least `desired` out,
    or `none` if the hop can never pay that much (asking for the whole
    reserve or more). Zero desired output needs zero input. -/
def quoteInForHop (h : Hop) (desired : Nat) : Option Nat :=
  if desired = 0 then some 0
  else if desired ≥ h.reserveOut then none
  else
    match findHi h.pair.pool h.in0 desired 1 128 with
    | none    => none
    | some hi => some (searchMinIn h.pair.pool h.in0 desired 0 hi 128)

/-- Quote an exact output along a path, walking the path *backwards*:
    the last hop must produce the final amount, so invert it first to
    learn what the previous hop must produce, and so on to the start.
    The list argument is the already-reversed path. -/
def quoteExactOutRev : Path → Nat → Option Nat
  | [],       desired => some desired
  | hop :: rest, desired =>
      match quoteInForHop hop desired with
      | none     => none
      | some req => quoteExactOutRev rest req

/-- Required input for a desired output along `path`, rounded *up*
    (ceiling): the result is the smallest input with
    `quoteExactIn path result ≥ desired`. `none` if any hop on the path
    cannot produce what is asked of it. -/
def quoteExactOut (path : Path) (desired : Nat) : Option Nat :=
  quoteExactOutRev path.reverse desired

/-! ## Route selection -/

/-- A candidate route scored for a given input amount. -/
structure ScoredRoute where
  name  : String
  path  : Path
  amtIn : Nat
  amtOut : Nat
  deriving Repr

/-- Score every candidate route for `amtIn` with an exact-in quote. -/
def scoreRoutes (candidates : List (String × Path)) (amtIn : Nat) :
    List ScoredRoute :=
  candidates.map fun (name, path) =>
    { name, path, amtIn, amtOut := quoteExactIn path amtIn }

/-- Pick the scored route with the best output. Ties keep the earlier
    route (so a direct route is preferred over an equal two-hop route:
    fewer hops, less that can go wrong). -/
def bestOf : List ScoredRoute → Option ScoredRoute
  | []        => none
  | r :: rest =>
      some (rest.foldl (fun best r => if r.amtOut > best.amtOut then r else best) r)

/-- Score the candidates for `amtIn` and return the best one. -/
def bestRoute (candidates : List (String × Path)) (amtIn : Nat) :
    Option ScoredRoute :=
  bestOf (scoreRoutes candidates amtIn)

/-! ## Guards: slippage, deadline, zero amount -/

/-- Why a swap was rejected by the guards. -/
inductive SwapError where
  | SlippageExceeded
  | Expired
  | ZeroAmount
  deriving DecidableEq, Repr, BEq

/-- Human-readable guard failure, for display only. -/
def SwapError.describe : SwapError → String
  | .SlippageExceeded => "slippage exceeded: quoted output is below minOut"
  | .Expired          => "expired: current time is past the deadline"
  | .ZeroAmount       => "zero amount: input amount must be positive"

/-- Guard a quoted swap before it is handed to any execution layer.

    * `amtIn = 0`            → `ZeroAmount`
    * `now > deadline`       → `Expired` (a swap at exactly `deadline` is
                               still valid; `now` is a parameter — this
                               module never reads a wall clock)
    * `quotedOut < minOut`   → `SlippageExceeded`

    On success returns the quoted output, so callers thread the checked
    value, not the unchecked one. -/
def checkSwap (quotedOut minOut deadline now amtIn : Nat) :
    Except SwapError Nat :=
  if amtIn = 0 then .error .ZeroAmount
  else if now > deadline then .error .Expired
  else if quotedOut < minOut then .error .SlippageExceeded
  else .ok quotedOut

/-- Test helper: is this guard result exactly the expected rejection? -/
def errIs (res : Except SwapError Nat) (e : SwapError) : Bool :=
  match res with
  | .error err => err == e
  | .ok _      => false

/-- Test helper: is this guard result `ok` with exactly this output? -/
def okIs (res : Except SwapError Nat) (v : Nat) : Bool :=
  match res with
  | .ok out => out == v
  | .error _ => false

/-! ## Demo universe: pools and routes for A → C

    Pool orientation (see header): for each `PairPool`, `r0` is the
    reserve of `token0` and `r1` the reserve of `token1`. All pools here
    charge a 30 bps (0.30%) fee. -/

/-- A/B pool: 10,000 A against 10,000 B. -/
def poolAB : PairPool :=
  { token0 := .A, token1 := .B, pool := ⟨10000, 10000, 10000, 30⟩ }

/-- B/C pool: 10,000 B against 10,000 C. -/
def poolBC : PairPool :=
  { token0 := .B, token1 := .C, pool := ⟨10000, 10000, 10000, 30⟩ }

/-- A/C pool, *shallow*: only 1,000 on each side — routing A→B→C should
    beat trading directly against this pool. -/
def poolACShallow : PairPool :=
  { token0 := .A, token1 := .C, pool := ⟨1000, 1000, 1000, 30⟩ }

/-- A/C pool, *deep*: 100,000 on each side — the direct route should win
    here, because the two-hop route pays the fee (and the price impact)
    twice. -/
def poolACDeep : PairPool :=
  { token0 := .A, token1 := .C, pool := ⟨100000, 100000, 100000, 30⟩ }

/-- Two-hop route A → B → C. Both hops are fed their pool's `token0`
    (A into the AB pool, B into the BC pool), so both use `in0 = true`. -/
def pathTwoHop : Path := [{ pair := poolAB, in0 := true }, { pair := poolBC, in0 := true }]

/-- Direct route A → C against the shallow pool. -/
def pathDirectShallow : Path := [{ pair := poolACShallow, in0 := true }]

/-- Direct route A → C against the deep pool. -/
def pathDirectDeep : Path := [{ pair := poolACDeep, in0 := true }]

/-- Candidate routes when the direct A/C pool is shallow. -/
def candidatesShallow : List (String × Path) :=
  [("direct A->C (shallow pool)", pathDirectShallow), ("two-hop A->B->C", pathTwoHop)]

/-- Candidate routes when the direct A/C pool is deep. -/
def candidatesDeep : List (String × Path) :=
  [("direct A->C (deep pool)", pathDirectDeep), ("two-hop A->B->C", pathTwoHop)]

/-! ## Consistency tests — one PASS/FAIL line per check -/

/-- The checks, as (name, passed) pairs. Pure: they run identically in
    the demo driver and anywhere else. -/
def tests : List (String × Bool) :=
  let amtIn   := 1000
  let wantOut := 500
  -- exact-out quote for the two-hop route, reused by the round-trip check
  let reqIn   := quoteExactOut pathTwoHop wantOut
  -- manual hop-by-hop composition, written out longhand
  let manual  := Poc.Amm.quoteOut poolBC.pool true
                   (Poc.Amm.quoteOut poolAB.pool true amtIn)
  let bestShallow := bestRoute candidatesShallow amtIn
  let bestDeep    := bestRoute candidatesDeep amtIn
  let goodQuote   := quoteExactIn pathTwoHop amtIn
  [ -- Round-trip: the router never promises more than it delivers.
    ("exactOut-then-exactIn round-trip delivers at least the promised output",
      match reqIn with
      | some req => quoteExactIn pathTwoHop req ≥ wantOut
      | none     => false),
    -- Minimality: one unit less input must NOT reach the promised output,
    -- i.e. the exact-out quote is a true ceiling, not an overcharge.
    ("exactOut quote is minimal (one less input falls short)",
      match reqIn with
      | some req => req = 0 ∨ quoteExactIn pathTwoHop (req - 1) < wantOut
      | none     => false),
    ("multi-hop quoteExactIn equals manual hop-by-hop composition",
      quoteExactIn pathTwoHop amtIn = manual),
    ("best route with a shallow direct pool is the two-hop route",
      match bestShallow with
      | some r => r.name = "two-hop A->B->C"
      | none   => false),
    ("best route with a deep direct pool is the direct route",
      match bestDeep with
      | some r => r.name = "direct A->C (deep pool)"
      | none   => false),
    ("slippage guard rejects a quote below minOut",
      errIs (checkSwap goodQuote (goodQuote + 1) 2000 1000 amtIn) .SlippageExceeded),
    ("deadline guard rejects an expired swap",
      errIs (checkSwap goodQuote 1 999 1000 amtIn) .Expired),
    ("zero amount is rejected",
      errIs (checkSwap goodQuote 0 2000 1000 0) .ZeroAmount),
    ("a quote within slippage and deadline passes the guards",
      okIs (checkSwap goodQuote goodQuote 2000 1000 amtIn) goodQuote) ]

/-! ## Driver -/

/-- Print one scored route line. -/
def printRoute (r : ScoredRoute) : IO Unit :=
  IO.println s!"  {r.name}: {r.amtIn} A in -> {r.amtOut} C out"

/-- Print the result of a guard check. -/
def printGuard (label : String) (res : Except SwapError Nat) : IO Unit :=
  match res with
  | .ok out    => IO.println s!"  {label}: OK (out = {out})"
  | .error err => IO.println s!"  {label}: REJECTED — {err.describe}"

/-- Demo + test driver: quotes both A→C routes for a sample swap, picks
    the best, shows the guards, then runs the consistency suite with one
    PASS/FAIL line per check and a summary. -/
def runDemo : IO Unit := do
  let amtIn := 1000
  IO.println "=== Swap router / quoter PoC (quotes + guards only; no execution) ==="
  IO.println s!"Sample swap: {amtIn} A -> C"
  IO.println "Candidate routes (shallow direct A/C pool):"
  let scored := scoreRoutes candidatesShallow amtIn
  for r in scored do printRoute r
  match bestOf scored with
  | some best =>
      IO.println s!"Chosen route: {best.name} ({best.amtOut} C out)"
      -- Exact-out view of the same chosen route: what must go in for 500 C?
      match quoteExactOut best.path 500 with
      | some req =>
          IO.println s!"Exact-out on chosen route: 500 C out requires {req} A in"
      | none =>
          IO.println "Exact-out on chosen route: 500 C out is not reachable"
      IO.println "Guard checks on the chosen quote (deadline 2000, now 1000):"
      printGuard "minOut = quoted out (exact)" (checkSwap best.amtOut best.amtOut 2000 1000 amtIn)
      printGuard "minOut = quoted out + 1 (too tight)" (checkSwap best.amtOut (best.amtOut + 1) 2000 1000 amtIn)
      printGuard "now = 3000 (past deadline)" (checkSwap best.amtOut 1 2000 3000 amtIn)
      printGuard "amount in = 0" (checkSwap best.amtOut 0 2000 1000 0)
  | none =>
      IO.println "Chosen route: none (no candidates)"
  IO.println "--- Consistency tests ---"
  let mut passed := 0
  for (name, ok) in tests do
    if ok then passed := passed + 1
    IO.println s!"{if ok then "PASS" else "FAIL"}: {name}"
  IO.println s!"SUMMARY: {passed}/{tests.length} PASS, {tests.length - passed} FAIL"

end Poc.Swap

/-- Entry point for the `poc-swap` executable; `runDemo` above is the
    actual driver. (The AMM demo entry lives at `Poc.Amm.demoMain`
    behind the `Poc.AmmExe` wrapper, so this root `main` is free.) -/
def main : IO Unit := Poc.Swap.runDemo
