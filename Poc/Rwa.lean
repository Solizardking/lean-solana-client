/-!
# Poc.Rwa — Solana RWAs & tokenized equities: Sunrise × Backpack, proved

A pure-Lean 4 model of **Sunrise-issued tokenized equities** on
Solana — real-world-asset (RWA) tokens issued by **Backpack
Securities** and distributed via **Sunrise** — built the way the
other PoCs in this repo are built: `Nat`/`String` data, the
ecosystem's own rules as executable functions, and its safety
claims as kernel-checked theorems (zero proof gaps, zero
native-code evaluation shortcuts).

Grounding facts (verified on-chain / from the fleet's Sunrise
monitor, `~/workspace/sun-dashboard/worker.src.js`, 2026-11-24):

* **The issuer fingerprint.** Sunrise-issued tokenized equities are
  issued by Backpack Securities, distributed via Sunrise. A mint is
  Sunrise-issued **iff** it is a Token-2022 mint whose freeze
  authority, metadata update authority, permanent delegate,
  metadata pointer, pausable and confidential-transfer authorities
  are **all** the Sunrise issuer wallet
  `2cVYpagTt7ZGc3mmTXBa7fAznUtx5DUu6aCq8uVDaf4a` **and** whose
  on-chain tokenMetadata name reads
  `"<Name> - Backpack Securities"`. 93 mints passed every check in
  the 2026-11-24 on-chain re-scan. **xStocks mints fail this
  fingerprint and are excluded** — a different issuer's tokenized
  equity is not a Sunrise asset, however similar the ticker looks.
* **Backpack market data.** Backpack Exchange
  (`api.backpack.exchange`) provides public read-only market data;
  a Sunrise asset may have a Backpack perp symbol
  `"<TICKER>.US_USDC_PERP"`. Authenticated Backpack trading is
  **NOT** enabled — the Backpack skill in this fleet is a
  read-only market-data client, and this model uses it only as a
  second price leg to cross-check the Solana spot price against.
* **The Sunrise API posture is "awaiting key".** The Sunrise
  developer API launched 2026-11-16 (docs at docs.sunrise.xyz), but
  its base URL and auth header style were not publicly verified
  and no API key is bound — so **no live execution is modeled
  anywhere in this file**. Quotes here are gated, never executed.

## Layer A — the issuer fingerprint

`MintRecord` carries exactly the on-chain facts the fingerprint
checks: Token-2022-ness, the six mint authorities, and the two
names (the display name and the on-chain metadata name).
`isSunriseIssued` is the fingerprint itself, and the theorems say
what passing it guarantees (every authority is the issuer, the
metadata name has the Backpack Securities suffix) and what failing
any one leg does (a freeze-authority mismatch, or a non-Token-2022
mint, can never be issued).

## Layer B — backing and lifecycle

An `Equity` is a tokenized share claim: **1 token = 1 underlying
share claim**, with `custody` (underlying shares held) and
`supply` (tokens outstanding) in micro-units. The one law of the
layer is `Backed`: `supply ≤ custody` — there is never more claim
outstanding than shares held. The lifecycle operations are the
ones an issuer performs: `depositCustody` (shares arrive),
`mintTokens` (issue claims against custody — never beyond it,
never while paused), `redeem` (burn claims and release shares —
both sides drop together, so redemption can never change the
backing headroom), and `split` (a stock split scales custody and
supply by the same factor). Every preservation claim is
proved: `mint_preserves_backed`, `redeem_preserves_backed`,
`redeem_headroom_invariant`, `deposit_preserves_backed`,
`split_preserves_backed`, plus the rejection theorems
`mint_paused_none` and `redeem_too_much_none`. `transferOk` is the
holder-side gate: a transfer needs an unpaused equity, an
unfrozen holding, and sufficient balance (the freeze authority in
Layer A is what makes a frozen holding possible at all).

## Layer C — Backpack cross-venue deviation and the quote gate

Two venues price the same asset: Solana spot and the Backpack
perp mark. `deviationBps` is the absolute gap in basis points
(prices are `Nat` micro-USDC); `flagged` marks a gap over a
threshold. `acceptQuote` is the composed gate a quote must pass
before anyone acts on it: the mint passes the Sunrise fingerprint
(Layer A), the equity is unpaused and backed (Layer B), and the
cross-venue deviation is within threshold (Layer C).
`acceptQuote_facts` states exactly what an acceptance guarantees.

## Honest boundaries — what is NOT here

* **Custody is modeled, not read.** `custody` is a number in the
  model. Nothing here reads a custodian's books, a broker
  statement, or an on-chain reserve account; the theorems say the
  *accounting* preserves backing, not that any real custodian
  holds any real shares.
* **No live prices.** The demo's prices are labeled SAMPLE values.
  Backpack's public read-only market data is a real second leg in
  the fleet's monitor, but this Lean model consumes no network
  data at all.
* **No Sunrise API execution.** The Sunrise developer API adapter
  posture is "awaiting key" (base URL unverified, no key bound).
  Nothing is quoted against the real API, and nothing is executed.
* **No Backpack authenticated trading.** Read-only market data
  only; no orders, no account, no keys.
* **A claim model, not a legal instrument.** A tokenized equity
  here is a claim model — 1 token = 1 share claim in the
  accounting. Nothing in this file says anything about legal
  title, dividends, voting rights, or redemption rights in law.
* **Nat ids for pubkeys.** Per this repo's convention, public keys
  are modeled as `Nat` ids (the quote gate uses a fixed
  `issuerId`); the real issuer wallet string is the one in the
  header above.
* **No on-chain run.** Nothing is signed or submitted; no wallet
  is touched. The registry below carries real mint addresses as
  data (verified 2026-11-24), but the model never reads them from
  the chain.
-/

namespace Poc.Rwa

/-! ## Layer A — the issuer fingerprint -/

/-- The fixed issuer id the quote gate checks against. Per this
    repo's convention pubkeys are `Nat` ids; the real Sunrise
    issuer wallet is
    `2cVYpagTt7ZGc3mmTXBa7fAznUtx5DUu6aCq8uVDaf4a` (see header). -/
def issuerId : Nat := 1

/-- The six authorities the Sunrise fingerprint pins to the
    issuer: freeze authority, metadata update authority, permanent
    delegate, metadata pointer authority, pausable authority, and
    confidential-transfer authority. -/
structure MintAuthorities where
  freezeAuth : Nat
  metadataUpdateAuth : Nat
  permanentDelegate : Nat
  metadataPointerAuth : Nat
  pausableAuth : Nat
  confidentialTransferAuth : Nat
deriving DecidableEq, Repr

/-- The on-chain facts of one mint that the fingerprint reads:
    whether it is a Token-2022 mint, its six authorities, its
    display name, and its on-chain tokenMetadata name. -/
structure MintRecord where
  token2022 : Bool
  auth : MintAuthorities
  displayName : String
  metadataName : String
deriving DecidableEq, Repr

/-- The Sunrise issuer fingerprint: Token-2022, all six
    authorities equal to the issuer, and the on-chain metadata
    name reads `"<displayName> - Backpack Securities"`. -/
def fingerprintOk (m : MintRecord) (issuer : Nat) : Bool :=
  m.token2022 &&
  decide (m.auth.freezeAuth = issuer) &&
  decide (m.auth.metadataUpdateAuth = issuer) &&
  decide (m.auth.permanentDelegate = issuer) &&
  decide (m.auth.metadataPointerAuth = issuer) &&
  decide (m.auth.pausableAuth = issuer) &&
  decide (m.auth.confidentialTransferAuth = issuer) &&
  decide (m.metadataName =
    m.displayName ++ " - Backpack Securities")

/-- A mint is Sunrise-issued iff it passes the fingerprint for the
    Sunrise issuer. xStocks mints fail this and are excluded. -/
def isSunriseIssued (m : MintRecord) (issuer : Nat) : Bool :=
  fingerprintOk m issuer

/-- **Theorem (fingerprint extraction).** A mint that passes the
    fingerprint is Token-2022, every one of its six authorities is
    the issuer, and its metadata name carries the Backpack
    Securities suffix. -/
theorem issued_facts {m : MintRecord} {issuer : Nat}
    (h : isSunriseIssued m issuer = true) :
    m.token2022 = true ∧ m.auth.freezeAuth = issuer ∧
    m.auth.metadataUpdateAuth = issuer ∧
    m.auth.permanentDelegate = issuer ∧
    m.auth.metadataPointerAuth = issuer ∧
    m.auth.pausableAuth = issuer ∧
    m.auth.confidentialTransferAuth = issuer ∧
    m.metadataName = m.displayName ++ " - Backpack Securities" := by
  simp only [isSunriseIssued, fingerprintOk, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Theorem.** A passing mint's freeze authority is the issuer —
    the leg that excludes the xStocks mints in practice. -/
theorem issued_freeze {m : MintRecord} {issuer : Nat}
    (h : isSunriseIssued m issuer = true) :
    m.auth.freezeAuth = issuer :=
  (issued_facts h).2.1

/-- **Theorem.** A freeze-authority mismatch can never be
    Sunrise-issued, whatever the other fields say. -/
theorem not_issued_of_freeze_mismatch {m : MintRecord}
    {issuer : Nat} (h : m.auth.freezeAuth ≠ issuer) :
    isSunriseIssued m issuer = false := by
  have hd : decide (m.auth.freezeAuth = issuer) = false := by
    simp [h]
  simp [isSunriseIssued, fingerprintOk, hd]

/-- **Theorem.** A non-Token-2022 mint can never be
    Sunrise-issued. -/
theorem not_issued_of_not_token2022 {m : MintRecord}
    {issuer : Nat} (h : m.token2022 = false) :
    isSunriseIssued m issuer = false := by
  simp [isSunriseIssued, fingerprintOk, h]

/-! ## Layer B — backing and lifecycle -/

/-- A tokenized equity: a claim token where 1 token = 1
    underlying share claim. `custody` (underlying shares held) and
    `supply` (tokens outstanding) are in micro-units; `paused` is
    the issuer's pause switch (the pausable authority of Layer A
    is what can set it on-chain). -/
structure Equity where
  ticker : String
  displayName : String
  mint : String
  backpackSymbol : String
  custody : Nat
  supply : Nat
  paused : Bool
deriving DecidableEq, Repr

/-- The backing law: never more claim outstanding than shares
    held in custody. -/
def Backed (e : Equity) : Prop := e.supply ≤ e.custody

/-- Deposit underlying shares into custody. Always succeeds;
    supply is untouched. -/
def depositCustody (e : Equity) (n : Nat) : Option Equity :=
  some { e with custody := e.custody + n }

/-- Mint claim tokens against custody. Fails while paused, and
    fails if the new supply would exceed custody — claims are
    only ever issued against shares actually held. -/
def mintTokens (e : Equity) (n : Nat) : Option Equity :=
  if e.paused then none
  else if e.supply + n ≤ e.custody then
    some { e with supply := e.supply + n }
  else none

/-- Redeem claim tokens for underlying shares: fails while
    paused, and fails if asked for more than the outstanding
    supply. On success **both** custody and supply drop by `n` —
    the claim is burned and the share leaves with it. -/
def redeem (e : Equity) (n : Nat) : Option Equity :=
  if e.paused then none
  else if n ≤ e.supply then
    some { e with custody := e.custody - n, supply := e.supply - n }
  else none

/-- A stock split by factor `k`: custody and supply scale by the
    same factor, so every holder's share of the backing is
    unchanged. A zero factor is not a split. -/
def split (e : Equity) (k : Nat) : Option Equity :=
  if k = 0 then none
  else some { e with custody := e.custody * k, supply := e.supply * k }

/-- One holder's position: a balance, and a frozen flag (the
    freeze authority of Layer A made concrete). -/
structure Holding where
  balance : Nat
  frozen : Bool
deriving DecidableEq, Repr

/-- The holder-side transfer gate: the equity is unpaused, the
    holding is not frozen, and the amount is within balance. -/
def transferOk (e : Equity) (h : Holding) (n : Nat) : Bool :=
  !e.paused && !h.frozen && decide (n ≤ h.balance)

/-- **Theorem.** Anything `mintTokens` returns is backed: its
    supply does not exceed its custody. -/
theorem mint_supply_le_custody {e : Equity} {n : Nat}
    {e' : Equity} (h : mintTokens e n = some e') :
    e'.supply ≤ e'.custody := by
  unfold mintTokens at h
  split at h
  · simp at h
  · split at h
    · next hle =>
      have h2 : ({ e with supply := e.supply + n } : Equity) = e' :=
        Option.some.inj h
      rw [← h2]
      exact hle
    · simp at h

/-- **Theorem.** Minting preserves backing. -/
theorem mint_preserves_backed {e : Equity} (_hb : Backed e)
    {n : Nat} {e' : Equity} (h : mintTokens e n = some e') :
    Backed e' :=
  mint_supply_le_custody h

/-- **Theorem.** Redemption preserves backing. -/
theorem redeem_preserves_backed {e : Equity} (hb : Backed e)
    {n : Nat} {e' : Equity} (h : redeem e n = some e') :
    Backed e' := by
  have hb' : e.supply ≤ e.custody := hb
  unfold redeem at h
  split at h
  · simp at h
  · split at h
    · next hle =>
      have h2 : ({ e with custody := e.custody - n, supply := e.supply - n } : Equity) = e' := Option.some.inj h
      rw [← h2]
      show e.supply - n ≤ e.custody - n
      omega
    · simp at h

/-- **Theorem (headroom invariant).** Redemption moves custody
    and supply by the same amount, so the backing headroom
    `custody - supply` is exactly unchanged. -/
theorem redeem_headroom_invariant {custody supply n : Nat}
    (h1 : n ≤ supply) (h2 : supply ≤ custody) :
    (custody - n) - (supply - n) = custody - supply := by
  omega

/-- **Theorem.** Depositing custody preserves backing. -/
theorem deposit_preserves_backed {e : Equity} (hb : Backed e)
    {n : Nat} {e' : Equity} (h : depositCustody e n = some e') :
    Backed e' := by
  have hb' : e.supply ≤ e.custody := hb
  have h2 : ({ e with custody := e.custody + n } : Equity) = e' :=
    Option.some.inj h
  rw [← h2]
  show e.supply ≤ e.custody + n
  omega

/-- **Theorem.** A split preserves backing: scaling both sides by
    the same factor preserves the inequality. -/
theorem split_preserves_backed {e : Equity} (hb : Backed e)
    {k : Nat} {e' : Equity} (h : split e k = some e') :
    Backed e' := by
  have hb' : e.supply ≤ e.custody := hb
  unfold split at h
  split at h
  · simp at h
  · have h2 : ({ e with custody := e.custody * k, supply := e.supply * k } : Equity) = e' := Option.some.inj h
    rw [← h2]
    show e.supply * k ≤ e.custody * k
    exact Nat.mul_le_mul_right k hb'

/-- **Theorem.** A paused equity cannot mint. -/
theorem mint_paused_none {e : Equity} (h : e.paused = true)
    (n : Nat) : mintTokens e n = none := by
  simp [mintTokens, h]

/-- **Theorem.** Redeeming more than the outstanding supply
    always fails. -/
theorem redeem_too_much_none {e : Equity} {n : Nat}
    (h : e.supply < n) : redeem e n = none := by
  unfold redeem
  split
  · rfl
  · split
    · next hle => exact (Nat.not_le.mpr h hle).elim
    · rfl

/-! ## Layer C — cross-venue deviation and the quote gate -/

/-- Cross-venue deviation in basis points between the Solana
    spot price and the Backpack perp mark (both `Nat`
    micro-USDC): `|spot - mark| * 10000 / mark`. A zero mark is
    no data, not a deviation — it reads 0 here and is the caller's
    problem to treat as missing, stated honestly. -/
def deviationBps (spot mark : Nat) : Nat :=
  if mark = 0 then 0
  else ((if spot ≥ mark then spot - mark else mark - spot)
    * 10000) / mark

/-- A price pair is flagged when its deviation exceeds the
    threshold `thr` (basis points). -/
def flagged (spot mark thr : Nat) : Bool :=
  decide (deviationBps spot mark > thr)

/-- **Theorem.** A price against itself has zero deviation. -/
theorem deviationBps_self (p : Nat) : deviationBps p p = 0 := by
  unfold deviationBps
  split
  · rfl
  · simp

/-- **Theorem (flag soundness).** A flagged pair's deviation
    really is over the threshold. -/
theorem flagged_sound {spot mark thr : Nat}
    (h : flagged spot mark thr = true) :
    deviationBps spot mark > thr := by
  simp only [flagged, decide_eq_true_eq] at h
  exact h

/-- **Theorem.** A pair within threshold is never flagged. -/
theorem not_flagged_of_within {spot mark thr : Nat}
    (h : deviationBps spot mark ≤ thr) :
    flagged spot mark thr = false := by
  unfold flagged
  rw [decide_eq_false_iff_not]
  exact Nat.not_lt.mpr h

/-- The quote gate: accept a quote only if the mint passes the
    Sunrise fingerprint for `issuerId`, the equity is unpaused
    and backed, and the spot/mark deviation is within threshold.
    Acceptance is a gate, not an execution — the Sunrise API
    posture is "awaiting key" (see header), so nothing is ever
    executed off the back of this function. -/
def acceptQuote (m : MintRecord) (e : Equity) (spot mark thr : Nat) :
    Bool :=
  isSunriseIssued m issuerId && !e.paused &&
  decide (e.supply ≤ e.custody) && !flagged spot mark thr

/-- **Theorem (quote gate soundness).** An accepted quote means
    the mint is Sunrise-issued, the equity is unpaused and
    backed, and the cross-venue deviation is not flagged. -/
theorem acceptQuote_facts {m : MintRecord} {e : Equity}
    {spot mark thr : Nat}
    (h : acceptQuote m e spot mark thr = true) :
    isSunriseIssued m issuerId = true ∧ e.paused = false ∧
    Backed e ∧ flagged spot mark thr = false := by
  simp only [acceptQuote, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : e.paused = false := by
    cases hp' : e.paused with
    | false => rfl
    | true => simp [hp'] at h
  have hf : flagged spot mark thr = false := by
    cases hf' : flagged spot mark thr with
    | false => rfl
    | true => simp [hf'] at h
  exact ⟨h.1.1.1, hp, h.1.2, hf⟩

/-! ## Registry demo data — five real Sunrise-issued assets -/

/-- The five registry assets of the demo: ticker, display name,
    mint, and candidate Backpack perp symbol — the fleet's
    original on-chain-verified five (2026-11-24; the full
    verified universe is 93 mints). Custody and supply start at
    zero: the demo deposits and mints from empty. -/
def registry : List Equity :=
  [ ⟨"AAPL", "Apple", "AAPLEDt8RpzPgXyhvFzkMBofvFSQw9gpeMCoUdPdLnB8",
      "AAPL.US_USDC_PERP", 0, 0, false⟩,
    ⟨"NVDA", "Nvidia", "NVDAVuiB7hwd3m5Wa1JuHNovPaPG6BH1QNztbKFxNjv",
      "NVDA.US_USDC_PERP", 0, 0, false⟩,
    ⟨"TSLA", "Tesla", "TSLAqBbv4CNCnzWFeB7LmydAyEiNMJtve7DYKLpdK4S",
      "TSLA.US_USDC_PERP", 0, 0, false⟩,
    ⟨"SPY", "State Street SPDR S&P 500 ETF Trust",
      "SPYBo66VJPFjh1pXMb9Le53kDYWTK1zzYVDeVRWtsbi",
      "SPY.US_USDC_PERP", 0, 0, false⟩,
    ⟨"QQQ", "Invesco QQQ Trust",
      "QQQvDYxG7g11Rr4rnaJqDddmP9ocH74YhE3mDaG37R9",
      "QQQ.US_USDC_PERP", 0, 0, false⟩ ]

/-- A Sunrise-shaped AAPL mint record: Token-2022, all six
    authorities the issuer (`issuerId` — the real wallet is in the
    header), metadata name with the Backpack Securities suffix. -/
def aaplSunriseMint : MintRecord :=
  ⟨true, ⟨issuerId, issuerId, issuerId, issuerId, issuerId,
    issuerId⟩, "Apple", "Apple - Backpack Securities"⟩

/-- An xStocks-style AAPL mint record: same display name, but a
    different freeze authority (id 99) — the fingerprint leg that
    excludes it. -/
def aaplXStocksStyleMint : MintRecord :=
  ⟨true, ⟨99, issuerId, issuerId, issuerId, issuerId, issuerId⟩,
    "Apple", "Apple - Backpack Securities"⟩

/-- Extract an operation's result or fall back (keeps the demo
    total; a wrong fallback fails the checks below). -/
def eqOr (o : Option Equity) (fallback : Equity) : Equity :=
  o.getD fallback

/-! ## Demo + test driver -/

/-- Demo + test driver. Lives under the namespace (not as the root
    `main`) so modules importing `Poc.Rwa` can own their own entry
    point; the `poc-rwa` exe root is the thin wrapper
    `Poc.RwaExe`. -/
def demoMain : IO Unit := do
  IO.println "== Poc.Rwa demo: Sunrise × Backpack tokenized equities =="
  IO.println "Sunrise-issued = Backpack Securities issuance, fingerprinted"
  IO.println "on-chain (Token-2022, six authorities = issuer, metadata name"
  IO.println "\"<Name> - Backpack Securities\"); xStocks mints fail it."
  IO.println s!"registry: {registry.length} assets (AAPL, NVDA, TSLA, SPY, QQQ) — real mints, verified 2026-11-24"
  -- Layer A: fingerprint.
  IO.println s!"fingerprint: Sunrise-shaped AAPL mint issued = {isSunriseIssued aaplSunriseMint issuerId}"
  IO.println s!"fingerprint: xStocks-style AAPL mint (freeze authority differs) issued = {isSunriseIssued aaplXStocksStyleMint issuerId}"
  -- Layer B: lifecycle on AAPL, from empty, micro-units.
  let e0 : Equity := ⟨"AAPL", "Apple",
    "AAPLEDt8RpzPgXyhvFzkMBofvFSQw9gpeMCoUdPdLnB8",
    "AAPL.US_USDC_PERP", 0, 0, false⟩
  let e1 := eqOr (depositCustody e0 1_000_000) e0
  IO.println s!"deposit custody 1000000 -> custody {e1.custody}, supply {e1.supply}"
  let e2 := eqOr (mintTokens e1 400_000) e1
  IO.println s!"mint 400000 -> custody {e2.custody}, supply {e2.supply} (backed: {decide (e2.supply ≤ e2.custody)})"
  let tooMuch := mintTokens e2 700_000
  IO.println s!"mint 700000 more (supply would exceed custody): {(tooMuch).isNone}"
  let e3 := eqOr (redeem e2 150_000) e2
  IO.println s!"redeem 150000 -> custody {e3.custody}, supply {e3.supply} (headroom {e3.custody - e3.supply}, unchanged)"
  let e4 := eqOr (split e3 2) e3
  IO.println s!"split 2:1 -> custody {e4.custody}, supply {e4.supply} (backed: {decide (e4.supply ≤ e4.custody)})"
  let pausedEq := { e4 with paused := true }
  IO.println s!"pause the equity -> mint blocked: {(mintTokens pausedEq 1).isNone}"
  -- Layer C: deviation + quote gate. SAMPLE prices, micro-USDC.
  let spotEq := 250_000_000
  let markEq := 250_000_000
  let spotDev := 250_000_000
  let markDev := 240_000_000
  IO.println s!"SAMPLE prices: spot {spotEq} vs mark {markEq} micro-USDC -> deviation {deviationBps spotEq markEq} bps"
  IO.println s!"SAMPLE prices: spot {spotDev} vs mark {markDev} micro-USDC -> deviation {deviationBps spotDev markDev} bps, flagged at 100 bps: {flagged spotDev markDev 100}"
  IO.println s!"quote gate: Sunrise + backed + unpaused + SAMPLE equal prices -> accept {acceptQuote aaplSunriseMint e4 spotEq markEq 100}"
  IO.println s!"quote gate: same but SAMPLE deviating prices -> accept {acceptQuote aaplSunriseMint e4 spotDev markDev 100}"

  let holder : Holding := ⟨500_000, false⟩
  let frozenHolder : Holding := ⟨500_000, true⟩
  let checks : List (String × Bool) :=
    [ ("fingerprint: Sunrise-shaped AAPL mint passes",
        isSunriseIssued aaplSunriseMint issuerId),
      ("fingerprint: xStocks-style mint (freeze authority differs) is excluded",
        !(isSunriseIssued aaplXStocksStyleMint issuerId)),
      ("fingerprint: non-Token-2022 mint is excluded",
        !(isSunriseIssued { aaplSunriseMint with
          token2022 := false } issuerId)),
      ("fingerprint: metadata name without the Backpack Securities suffix is excluded",
        !(isSunriseIssued { aaplSunriseMint with
          metadataName := "Apple" } issuerId)),
      ("registry: five real assets listed",
        decide (registry.length = 5)),
      ("lifecycle: deposit custody 1000000 lands, supply untouched",
        decide (e1.custody = 1_000_000) && decide (e1.supply = 0)),
      ("lifecycle: mint 400000 against custody succeeds, backed",
        decide (e2.supply = 400_000) &&
          decide (e2.supply ≤ e2.custody)),
      ("lifecycle: mint beyond custody is rejected",
        tooMuch.isNone),
      ("lifecycle: mint while paused is rejected",
        (mintTokens pausedEq 1).isNone),
      ("lifecycle: redeem 150000 drops custody and supply together",
        decide (e3.custody = 850_000) && decide (e3.supply = 250_000)),
      ("lifecycle: redeem headroom is unchanged (600000 before and after)",
        decide (e2.custody - e2.supply = 600_000) &&
          decide (e3.custody - e3.supply = 600_000)),
      ("lifecycle: redeem more than supply is rejected",
        (redeem e3 250_001).isNone),
      ("lifecycle: split 2:1 doubles custody and supply, backed",
        decide (e4.custody = 1_700_000) &&
          decide (e4.supply = 500_000) &&
          decide (e4.supply ≤ e4.custody)),
      ("lifecycle: split by zero is rejected",
        (split e3 0).isNone),
      ("transfer: unpaused equity, unfrozen holder, within balance — ok",
        transferOk e4 holder 500_000),
      ("transfer: frozen holding is rejected",
        !(transferOk e4 frozenHolder 1)),
      ("transfer: amount above balance is rejected",
        !(transferOk e4 holder 500_001)),
      ("deviation: SAMPLE equal prices give 0 bps, not flagged at 100",
        decide (deviationBps spotEq markEq = 0) &&
          !(flagged spotEq markEq 100)),
      ("deviation: SAMPLE spot 250000000 vs mark 240000000 is 416 bps, flagged at 100",
        decide (deviationBps spotDev markDev = 416) &&
          flagged spotDev markDev 100),
      ("quote gate: accepts Sunrise + backed + unpaused + within threshold (SAMPLE prices)",
        acceptQuote aaplSunriseMint e4 spotEq markEq 100),
      ("quote gate: rejects a flagged deviation (SAMPLE prices)",
        !(acceptQuote aaplSunriseMint e4 spotDev markDev 100)),
      ("quote gate: rejects a non-Sunrise mint",
        !(acceptQuote aaplXStocksStyleMint e4 spotEq markEq 100)),
      ("quote gate: rejects a paused equity",
        !(acceptQuote aaplSunriseMint pausedEq spotEq markEq 100)) ]
  let mut passed := 0
  for (name, ok) in checks do
    IO.println (if ok then s!"PASS {name}" else s!"FAIL {name}")
    if ok then passed := passed + 1
  IO.println s!"SUMMARY: {passed}/{checks.length} checks passed"
  if passed = checks.length then
    IO.println "RESULT: PASS"
  else
    IO.println "RESULT: FAIL"
    IO.Process.exit 1

end Poc.Rwa
