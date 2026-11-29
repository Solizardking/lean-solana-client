/-!
# Perps paper-trading desk (PoC)

A tiny perpetuals **paper-trading** desk in pure Lean 4 (core only, no
imports, no external dependencies). It is the Lean counterpart of the Python
reference PoC in `~/workspace/poc-apps/perps-desk/`, reworked for this repo's
integer-only, stdin-driven conventions.

Paper only — no wallets, no signing, no network, no real orders, ever.

## Data boundary

Market data enters through exactly one boundary: **line commands on stdin**.

```
price <SYM> <markMicro> <fundingPpmPerHour>   feed / update a market
open <SYM> <long|short> <notionalMicro> <lev> open a paper position
tick <hours>                                  advance the desk clock
positions                                     open positions, marked to market
close <id>                                    close a position at current mark
account                                       balance / margin / realized PnL
markets                                       markets fed so far
reset                                         back to the $10,000 paper account
```

Today those lines come from a terminal, a file, or the built-in demo script.
The future live source is this client's own stack: marks and funding would be
produced from Solana RPC / TPU-side reads (e.g. a Phoenix-style perps venue)
and written to this same boundary — the desk core below is pure and would not
change. Prices and notionals are integers in **micro-units**
(`1_000_000 = $1`); funding is in **ppm per hour** (`10 = 0.0010 %/hr`).
All math is `Int` — no floats anywhere.

With no stdin input (or the arg `demo`), the program runs a scripted demo on
clearly-labeled SAMPLE marks, then the self-test suite (one PASS/FAIL line
per check, plus a summary).

## What is modeled

* Isolated-margin positions: entry mark, `margin = notional / lev`, opening
  rejected when margin exceeds free balance (`balance − margin in use`).
* Mark-to-market price PnL: `sign · notional · (mark − entry) / entry`.
* Funding approximation: the *current* hourly funding rate applied flat over
  the hours held (desk clock, advanced by `tick`), on entry notional:
  `−sign · fundingPpm · notional · hours / 1_000_000`. Longs pay when funding
  is positive, shorts receive; the sign flips with the rate.
* Estimated liquidation price (displayed, **not enforced**): a simple
  isolated-margin approximation, `entry · (1 ∓ 1/lev)` — long below entry,
  short above. It ignores maintenance-margin tiers, so a real position can
  be liquidated earlier.
* Closing realizes price PnL + funding PnL into the paper balance.

The side sign is applied *outside* the integer division in both PnL formulas.
That makes short PnL exactly the negation of long PnL for identical inputs —
proved below as `pricePnl_short_neg` and `fundingPnl_short_neg`, not just
tested.

## Limitations

* Fills are fictional-perfect: instant fill at mark, no slippage, no spread,
  no fees, no partial fills. Real perps trading is worse in every way.
* Funding is an approximation (current rate flat over the hold, integer
  division truncation), not a sum of each hour's actual rate.
* Liquidation is estimated and displayed only; it is never enforced.
* Marks are whatever the input boundary says they are — the desk does not
  validate them against any venue. The demo's marks are SAMPLE data.
* State lives only for the duration of the run: no persistence, one user.
* This is research/education tooling, not trading advice.
-/

/-- Direction of a position. -/
inductive Side where
  | long
  | short
deriving DecidableEq, Repr

/-- `+1` for long, `-1` for short. Applied outside any division in the PnL
    formulas, which is what makes the antisymmetry theorems below exact. -/
def Side.sign : Side → Int
  | .long => 1
  | .short => -1

def Side.parse : String → Option Side
  | "long" => some .long
  | "short" => some .short
  | _ => none

def Side.label : Side → String
  | .long => "long"
  | .short => "short"

/-- A market as fed through the input boundary. `markMicro` is the mark price
    in micro-USD; `fundingPpmPerHour` is the hourly funding rate in ppm. -/
structure Market where
  sym : String
  markMicro : Int
  fundingPpmPerHour : Int
deriving Repr

/-- An open paper position. `openedHour` is the desk clock at open time, so
    funding accrues against `Desk.clockHours`. -/
structure Position where
  id : Nat
  sym : String
  side : Side
  notionalMicro : Int
  lev : Int
  entryMicro : Int
  marginMicro : Int
  openedHour : Int
deriving Repr

/-- The whole desk: pure state, threaded through every command. -/
structure Desk where
  balanceMicro : Int
  realizedMicro : Int
  nextId : Nat
  clockHours : Int
  markets : List Market
  positions : List Position
deriving Repr

/-- Paper account start: $10,000 in micro-units. -/
def startBalanceMicro : Int := 10_000 * 1_000_000

def emptyDesk : Desk where
  balanceMicro := startBalanceMicro
  realizedMicro := 0
  nextId := 1
  clockHours := 0
  markets := []
  positions := []

/-- Mark-to-market price PnL in micro-units:
    `sign · (notional · (mark − entry) / entry)`. -/
def pricePnl (side : Side) (notional entry mark : Int) : Int :=
  side.sign * (notional * (mark - entry) / entry)

/-- Accrued funding PnL in micro-units under the flat-rate approximation:
    `−sign · (fundingPpm · notional · hours / 1_000_000)`.
    Longs pay when funding is positive. -/
def fundingPnl (side : Side) (fundingPpm notional hours : Int) : Int :=
  -side.sign * (fundingPpm * notional * hours / 1_000_000)

/-- Isolated margin required: `notional / lev`. -/
def marginOf (notional lev : Int) : Int :=
  notional / lev

/-- Rough isolated-margin liquidation estimate (display only, not enforced):
    `entry · (lev ∓ 1) / lev`, i.e. `entry · (1 ∓ 1/lev)`. -/
def liqPrice (side : Side) (lev entry : Int) : Int :=
  match side with
  | .long => entry * (lev - 1) / lev
  | .short => entry * (lev + 1) / lev

/-- Short price PnL is exactly the negation of long price PnL for the same
    notional, entry and mark — the sign sits outside the division. -/
theorem pricePnl_short_neg (notional entry mark : Int) :
    pricePnl .short notional entry mark = - pricePnl .long notional entry mark := by
  simp [pricePnl, Side.sign]

/-- Short funding PnL is exactly the negation of long funding PnL. -/
theorem fundingPnl_short_neg (fundingPpm notional hours : Int) :
    fundingPnl .short fundingPpm notional hours =
      - fundingPnl .long fundingPpm notional hours := by
  simp [fundingPnl, Side.sign]

/-- A position opened and marked at the same price has zero price PnL. -/
theorem pricePnl_flat (side : Side) (notional entry : Int) :
    pricePnl side notional entry entry = 0 := by
  simp [pricePnl]

def Desk.market (d : Desk) (sym : String) : Option Market :=
  d.markets.find? (·.sym == sym)

def Desk.usedMargin (d : Desk) : Int :=
  d.positions.foldl (fun acc p => acc + p.marginMicro) 0

def Desk.freeMargin (d : Desk) : Int :=
  d.balanceMicro - d.usedMargin

def Desk.setPrice (d : Desk) (sym : String) (mark fundingPpm : Int) : Desk :=
  let m : Market := { sym, markMicro := mark, fundingPpmPerHour := fundingPpm }
  { d with markets := m :: d.markets.filter (·.sym != sym) }

def Desk.tick (d : Desk) (hours : Int) : Desk :=
  if hours ≤ 0 then d else { d with clockHours := d.clockHours + hours }

/-- `Option` → `Except` with a message (the bare prelude has no `Option.okOr`). -/
def requireSome {α : Type} (o : Option α) (msg : String) : Except String α :=
  match o with
  | some a => .ok a
  | none => .error msg

/-- Open a position at the current mark. Fails (with the desk unchanged) when
    the market is unknown, the arguments are degenerate, or the required
    margin exceeds free margin. -/
def Desk.openPos (d : Desk) (sym : String) (side : Side) (notional lev : Int) :
    Except String (Desk × Nat) := do
  if lev < 1 then throw s!"leverage must be ≥ 1, got {lev}"
  if notional ≤ 0 then throw s!"notional must be positive, got {notional}"
  let m ← requireSome (d.market sym) s!"no price for {sym} — feed a `price` line first"
  if m.markMicro ≤ 0 then throw s!"mark for {sym} must be positive, got {m.markMicro}"
  let margin := marginOf notional lev
  if margin > d.freeMargin then
    throw s!"insufficient paper margin: need {margin} micro, free {d.freeMargin} micro"
  let pos : Position := {
    id := d.nextId, sym, side, notionalMicro := notional, lev,
    entryMicro := m.markMicro, marginMicro := margin, openedHour := d.clockHours }
  return ({ d with positions := d.positions ++ [pos], nextId := d.nextId + 1 }, pos.id)

/-- Total (price + funding) PnL of a position at the current mark/funding. -/
def Desk.posTotalPnl (d : Desk) (p : Position) : Int :=
  match d.market p.sym with
  | none => 0
  | some m =>
    pricePnl p.side p.notionalMicro p.entryMicro m.markMicro
      + fundingPnl p.side m.fundingPpmPerHour p.notionalMicro (d.clockHours - p.openedHour)

/-- Close a position at the current mark, realizing its total PnL into the
    paper balance. -/
def Desk.closePos (d : Desk) (id : Nat) : Except String (Desk × Int) := do
  let p ← requireSome (d.positions.find? (·.id == id)) s!"no open position #{id}"
  let _ ← requireSome (d.market p.sym) s!"no price for {p.sym} — cannot mark the close"
  let total := d.posTotalPnl p
  let d' := { d with
    balanceMicro := d.balanceMicro + total,
    realizedMicro := d.realizedMicro + total,
    positions := d.positions.filter (·.id != id) }
  return (d', total)

/-! ## Formatting and parsing (core Lean only) -/

/-- Format micro-units as dollars, truncating past cents: `10000000 → $10.00`. -/
def fmtMicro (v : Int) : String :=
  let sign := if v < 0 then "-" else ""
  let a := v.natAbs
  let cents := (a % 1_000_000) / 10_000
  let centsStr := if cents < 10 then s!"0{cents}" else s!"{cents}"
  s!"{sign}${a / 1_000_000}.{centsStr}"

/-- Like `fmtMicro`, but gains get an explicit `+`. -/
def fmtSigned (v : Int) : String :=
  if v > 0 then "+" ++ fmtMicro v else fmtMicro v

def parseNatChars : List Char → Option Nat
  | [] => none
  | cs =>
    cs.foldl (init := some 0) fun
      | some n, c => if c.isDigit then some (n * 10 + (c.toNat - 48)) else none
      | none, _ => none

def parseNatStr (s : String) : Option Nat :=
  parseNatChars s.toList

def parseInt (s : String) : Option Int :=
  match s.toList with
  | '-' :: rest => (parseNatChars rest).map fun n => -(n : Int)
  | '+' :: rest => (parseNatChars rest).map fun n => (n : Int)
  | cs => (parseNatChars cs).map fun n => (n : Int)

/-- Trim whitespace from both ends (the bare prelude has no `String.trim`). -/
def trimStr (s : String) : String :=
  let lead := s.toList.dropWhile (fun c => c.isWhitespace)
  let trail := lead.reverse.dropWhile (fun c => c.isWhitespace)
  String.ofList trail.reverse

/-! ## Command processor: the stdin boundary, as a pure function -/

def positionLine (d : Desk) (p : Position) : String :=
  match d.market p.sym with
  | none =>
    s!"#{p.id} {p.sym} {p.side.label} notional {fmtMicro p.notionalMicro} lev {p.lev}x \
       entry {fmtMicro p.entryMicro} (no current mark) margin {fmtMicro p.marginMicro}"
  | some m =>
    let pp := pricePnl p.side p.notionalMicro p.entryMicro m.markMicro
    let fp := fundingPnl p.side m.fundingPpmPerHour p.notionalMicro (d.clockHours - p.openedHour)
    s!"#{p.id} {p.sym} {p.side.label} notional {fmtMicro p.notionalMicro} lev {p.lev}x \
       entry {fmtMicro p.entryMicro} mark {fmtMicro m.markMicro} \
       pricePnL {fmtSigned pp} funding {fmtSigned fp} total {fmtSigned (pp + fp)} \
       liq~ {fmtMicro (liqPrice p.side p.lev p.entryMicro)} margin {fmtMicro p.marginMicro}"

def accountLine (d : Desk) : String :=
  s!"Paper account: balance {fmtMicro d.balanceMicro} | margin in use \
     {fmtMicro d.usedMargin} | free {fmtMicro d.freeMargin} | realized PnL \
     {fmtSigned d.realizedMicro} | open positions: {d.positions.length} | clock {d.clockHours}h"

/-- Execute one input line against the desk, returning the new desk and the
    lines to print. Unknown or malformed lines leave the desk unchanged. -/
def execCommand (d : Desk) (line : String) : Desk × List String :=
  let toks := ((trimStr line).splitOn " ").filter (· ≠ "")
  match toks with
  | [] => (d, [])
  | ["price", sym, markS, fundS] =>
    match parseInt markS, parseInt fundS with
    | some mark, some fund =>
      (d.setPrice sym mark fund,
       [s!"PRICE {sym}: mark {fmtMicro mark}, funding {fund} ppm/hr"])
    | _, _ => (d, [s!"bad price line: {trimStr line}"])
  | ["open", sym, sideS, notionalS, levS] =>
    match Side.parse sideS, parseInt notionalS, parseInt levS with
    | some side, some notional, some lev =>
      match d.openPos sym side notional lev with
      | .ok (d', id) =>
        let p := d'.positions.find? (·.id == id)
        let entry := p.map (·.entryMicro) |>.getD 0
        let margin := p.map (·.marginMicro) |>.getD 0
        (d', [s!"OPENED paper position #{id}: {side.label} {sym} notional \
                 {fmtMicro notional} @ {lev}x, entry {fmtMicro entry}, \
                 margin {fmtMicro margin}, approx liq {fmtMicro (liqPrice side lev entry)}"])
      | .error e => (d, [s!"OPEN REJECTED: {e}"])
    | _, _, _ => (d, [s!"bad open line: {trimStr line}"])
  | ["tick", hoursS] =>
    match parseInt hoursS with
    | some h =>
      if h ≤ 0 then (d, [s!"tick needs a positive hour count, got {h}"])
      else (d.tick h, [s!"TICK +{h}h (desk clock {d.clockHours + h}h; funding accrues on open positions)"])
    | none => (d, [s!"bad tick line: {trimStr line}"])
  | ["positions"] =>
    if d.positions.isEmpty then
      (d, ["No open paper positions.", accountLine d])
    else
      (d, d.positions.map (positionLine d) ++ [accountLine d])
  | ["close", idS] =>
    match parseNatStr idS with
    | some id =>
      match d.closePos id with
      | .ok (d', total) =>
        (d', [s!"CLOSED paper position #{id}: realized {fmtSigned total} | \
                 new paper balance {fmtMicro d'.balanceMicro}"])
      | .error e => (d, [s!"CLOSE REJECTED: {e}"])
    | none => (d, [s!"bad close line: {trimStr line}"])
  | ["account"] => (d, [accountLine d])
  | ["markets"] =>
    if d.markets.isEmpty then (d, ["No markets fed yet."])
    else (d, d.markets.map fun m =>
      s!"{m.sym}: mark {fmtMicro m.markMicro}, funding {m.fundingPpmPerHour} ppm/hr")
  | ["reset"] => (emptyDesk, [s!"Paper account reset to {fmtMicro startBalanceMicro}."])
  | _ => (d, [s!"unknown command: {trimStr line} (try: price | open | tick | positions | close | account | markets | reset)"])

/-! ## Self-tests: one PASS/FAIL line per check -/

def check (name : String) (ok : Bool) : String :=
  if ok then s!"PASS {name}" else s!"FAIL {name}"

def isError {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

/-- `Except` has no `BEq` in the bare prelude; compare an `ok` payload directly. -/
def eqOk (r : Except String Int) (v : Int) : Bool :=
  match r with
  | .ok x => x == v
  | .error _ => false

/-- A desk with SOL fed at $100.00 and 10 ppm/hr funding, one $1,000 long at
    5x opened — the shared fixture for the flow tests. -/
def fixtureDesk : Desk :=
  (emptyDesk.setPrice "SOL" 100_000_000 10)

def runTests : List String :=
  let t1 := pricePnl .long 1_000_000_000 100_000_000 110_000_000
  let t2 := pricePnl .long 1_000_000_000 100_000_000 95_000_000
  let t3 := pricePnl .short 1_000_000_000 100_000_000 110_000_000
  -- close-realizes flow: open at $100, mark to $110, close with 0h held.
  let flowClose : Except String Int :=
    match fixtureDesk.openPos "SOL" .long 1_000_000_000 5 with
    | .error e => .error e
    | .ok (d1, id) =>
      match (d1.setPrice "SOL" 110_000_000 10).closePos id with
      | .error e => .error e
      | .ok (d2, total) =>
        if d2.balanceMicro == startBalanceMicro + 100_000_000
            && d2.realizedMicro == total && d2.positions.isEmpty then
          .ok total
        else .error "balance/realized/positions mismatch"
  -- funding-over-time flow: open at $100, tick 10h, close at the same mark.
  let flowFunding : Except String Int :=
    match fixtureDesk.openPos "SOL" .long 1_000_000_000 5 with
    | .error e => .error e
    | .ok (d1, id) =>
      match (d1.tick 10).closePos id with
      | .error e => .error e
      | .ok (d2, total) =>
        if d2.balanceMicro == startBalanceMicro - 100_000 then .ok total
        else .error "funding not realized into balance"
  [ check "long pnl positive when mark rises (+$100 on $1,000 @ $100→$110)" (t1 == 100_000_000 && t1 > 0)
  , check "long pnl negative when mark falls (−$50 on $1,000 @ $100→$95)" (t2 == -50_000_000 && t2 < 0)
  , check "short pnl = −long pnl for same prices (sample, theorem pricePnl_short_neg)" (t3 == -t1)
  , check "short pnl = −long pnl at a second sample (down move)"
      (pricePnl .short 1_000_000_000 100_000_000 95_000_000
        == - pricePnl .long 1_000_000_000 100_000_000 95_000_000)
  , check "margin = notional / lev ($1,000 @ 5x = $200)" (marginOf 1_000_000_000 5 == 200_000_000)
  , check "margin check rejects oversized position ($100k notional @ 1x on a $10k account)"
      (isError (fixtureDesk.openPos "SOL" .long 100_000_000_000 1))
  , check "open without a fed price is rejected" (isError (emptyDesk.openPos "SOL" .long 1_000_000 1))
  , check "close realizes pnl into account balance (+$100)" (eqOk flowClose 100_000_000)
  , check "funding sign: long pays when funding > 0 (−$0.10 on $1,000, 10 ppm/hr, 10h)"
      (fundingPnl .long 10 1_000_000_000 10 == -100_000)
  , check "funding sign: short receives when funding > 0 (+$0.10)"
      (fundingPnl .short 10 1_000_000_000 10 == 100_000)
  , check "funding sign flips with the rate (long receives at −10 ppm/hr)"
      (fundingPnl .long (-10) 1_000_000_000 10 == 100_000)
  , check "funding accrues over tick and realizes on close (−$0.10)" (eqOk flowFunding (-100_000))
  , check "liquidation estimate brackets entry (long $80 < $100 < short $120 @ 5x)"
      (liqPrice .long 5 100_000_000 == 80_000_000
        && liqPrice .short 5 100_000_000 == 120_000_000)
  , check "flat mark means zero price pnl (theorem pricePnl_flat)"
      (pricePnl .long 1_000_000_000 100_000_000 100_000_000 == 0)
  ]

def testSummary (lines : List String) : String :=
  let passed := lines.countP (·.startsWith "PASS")
  s!"SUMMARY: {passed}/{lines.length} checks passed"

/-! ## Demo + entry point -/

/-- The scripted demo: SAMPLE marks only — not live data. Runs through the
    same `execCommand` boundary as stdin, so the demo exercises the real desk. -/
def demoScript : List String :=
  [ "price SOL 100000000 10"
  , "price BTC 60000000000 10"
  , "open SOL long 1000000000 5"
  , "open BTC short 5000000000 2"
  , "tick 10"
  , "price SOL 110000000 10"
  , "positions"
  , "account"
  , "close 1"
  , "positions"
  , "account"
  ]

def runDemoAndTests : IO Unit := do
  IO.println "Perps paper-trading desk (Lean PoC) — PAPER ONLY, no wallets, no signing, no network"
  IO.println "=== DEMO — SAMPLE marks (scripted, not live data) ==="
  let mut d := emptyDesk
  for cmd in demoScript do
    IO.println s!"> {cmd}"
    let (d', out) := execCommand d cmd
    d := d'
    for line in out do IO.println line
  IO.println "=== SELF-TESTS ==="
  let results := runTests
  for line in results do IO.println line
  IO.println (testSummary results)

partial def readStdinLines : IO (List String) := do
  let stdin ← IO.getStdin
  let rec loop (acc : List String) : IO (List String) := do
    let line ← stdin.getLine
    if line.isEmpty then return acc.reverse
    else loop (line :: acc)
  loop []

def main (args : List String) : IO Unit := do
  if args.contains "demo" then
    runDemoAndTests
  else
    let lines ← readStdinLines
    let cmds := lines.filter (fun l => !((trimStr l).isEmpty))
    if cmds.isEmpty then
      runDemoAndTests
    else
      let mut d := emptyDesk
      for cmd in cmds do
        let (d', out) := execCommand d cmd
        d := d'
        for line in out do IO.println line
