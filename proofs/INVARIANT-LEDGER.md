# Invariant Ledger — lean-solana-client (branch `slim-prove-speed`)

Every implicit invariant found in the target code, with: the statement as the
code actually relies on it, where it is relied on (`file:line`), and its status:

- **PROVED** — a theorem in `proofs/*.lean`, kernel-checked with
  `lake env lean` (exit 0), zero placeholder tactics in all of `proofs/`.
- **COUNTEREXAMPLE** — the natural statement is *false* of this code; the
  breaking input is concrete and the refutation is itself a kernel-checked
  theorem (mostly `decide` on the real definitions).
- **OPEN** — not proved and not refuted; the reason is stated honestly.

Already-proved theorems inside the source files themselves
(`Poc/Amm.lean`: `swap_out_lt_reserve`, `swap_k_nondecreasing`,
`removeLiq_le_reserves`, `addLiq_shares_positive`; `Poc/Perps.lean`:
`pricePnl_short_neg`, `fundingPnl_short_neg`, `pricePnl_flat`) are not
re-listed except where a *stronger or neighbouring* claim is at issue.

Proof files: `proofs/AmmInvariants.lean`, `proofs/PerpsInvariants.lean`,
`proofs/SwapInvariants.lean`, `proofs/AirdropInvariants.lean`,
`proofs/X402Invariants.lean`, `proofs/WireShims.lean`.
Check command for each: `export PATH="$HOME/.elan/bin:$PATH" && lake env lean proofs/<file>.lean`
from the repo root — all exit 0. One theorem (X-5) uses `native_decide`
and is flagged inline; it adds the standard `Lean.ofReduceBool` axiom
for that theorem only. Everything else is pure kernel proof.

---

## A. `Poc/Amm.lean` — constant-product AMM

Relied on throughout: `feeAfter` (L71), `quoteOut` (L76), `swap` (L85),
`addLiq` (L95), `removeLiq` (L105).

| # | Invariant | Relied on at | Status |
|---|-----------|--------------|--------|
| A-1 | Quotes are monotone in the input amount (`a ≤ b → quoteOut a ≤ quoteOut b`), both directions, any fee. The router's binary search (S-1) silently assumes this; nothing in the AMM states it. | `Poc/Swap.lean:119,130` searching over `quoteOut` (L76) | **PROVED** — `AmmInvariants.quoteOut_mono`, via `feeAfter_mono` and `curve_mono` (`y·a/(x+a)` monotone in `a`) |
| A-2 | On a swap the input reserve grows by exactly the full `amtIn` (fee is retained in-pool, not skimmed elsewhere). | `swap` L85–91 | **PROVED** — `AmmInvariants.swap_input_reserve` |
| A-3 | On a swap the output reserve shrinks by exactly the quoted output and never grows. | `swap` L85–91 | **PROVED** — `AmmInvariants.swap_output_reserve` |
| A-4 | A zero-input swap is the identity and pays 0. | `swap`/`quoteOut` L76–91 | **PROVED** — `AmmInvariants.swap_zero` |
| A-5 | Deposits grow both reserves by exactly the deposited amounts, in both branches of `addLiq`. | `addLiq` L95–103 | **PROVED** — `AmmInvariants.addLiq_reserves` |
| A-6 | Total LP shares never decrease on a deposit. | `addLiq` L95–103 | **PROVED** — `AmmInvariants.addLiq_shares_nondecreasing` |
| A-7 | `k = r0·r1` is non-decreasing under deposits (companion to the source's swap flagship). | `addLiq` L95–103 | **PROVED** — `AmmInvariants.addLiq_k_nondecreasing` |
| A-8 | Withdrawal payouts never exceed reserves even when the burn is clamped (`sh > shares`). The source proves this only for `sh ≤ shares`. | `removeLiq` L105–109 | **PROVED** — `AmmInvariants.removeLiq_le_reserves_all` |
| A-9 | Withdrawal is exactly conservative: payout + remaining reserve = original reserve, per token, for all `sh`. | `removeLiq` L105–109 | **PROVED** — `AmmInvariants.removeLiq_conservation` |
| A-10 | Burning the whole supply (`shares > 0`) drains both reserves exactly and leaves 0 shares — no stranded dust. | `removeLiq` L105–109 | **PROVED** — `AmmInvariants.removeLiq_all` |
| A-11 | Burning 0 shares pays 0 and changes nothing. | `removeLiq` L105–109 | **PROVED** — `AmmInvariants.removeLiq_zero` |
| A-12 | "A positive input into a positive pool pays a positive output." | assumed by any caller treating 0-out as impossible | **COUNTEREXAMPLE** — pool `⟨100,100,100,10001⟩`, `feeBps = 10001 > 10000`: `10000 − feeBps` truncates to 0 in `Nat`, so `quoteOut … true 10 = 0`, the swap pays 0 out, and the input reserve still absorbs the 10 (`r0 → 110`). The trader loses the full input. `AmmInvariants.counterexample_fee_over_10000` |
| A-13 | Same claim at a sane fee. | — | **COUNTEREXAMPLE** — dust: `quoteOut ⟨1000,1000,1000,30⟩ true 1 = 0` because `feeAfter = 1·9970/10000 = 0`. `AmmInvariants.counterexample_dust_input_zero_output` |
| A-14 | "Depositing positive amounts of both tokens always mints positive shares." (The source's positivity theorem covers only the empty pool.) | `addLiq` L100–103 (min-proportional branch) | **COUNTEREXAMPLE** — `addLiq ⟨1000,1000,10,30⟩ 1 1` mints `min (1·10/1000) (1·10/1000) = 0` shares while both reserves still absorb the deposit in full: a pure donation to existing LPs. `AmmInvariants.counterexample_small_deposit_mints_zero` |
| A-15 | "The first deposit is priced against the pool's existing reserves." | `addLiq` L95–99 branches on `shares = 0` only | **COUNTEREXAMPLE** — pool `⟨10000,10000,0,30⟩` (reserves present, zero shares): a 100/100 deposit is treated as a first deposit and mints `√(100·100) = 100` shares against a pool holding 100× the deposit. `AmmInvariants.counterexample_first_deposit_ignores_reserves` (with helper `sqrt_100_mul_100`) |
| A-16 | "`k` is conserved (equal) across a swap." | strengthening of the flagship `≤` | **COUNTEREXAMPLE** — with any fee actually charged, `k` *strictly* grows: 10000 into `⟨10⁶,10⁶,10⁶,30⟩` gives `k' > k` concretely. `AmmInvariants.counterexample_k_not_conserved` |
| A-17 | "Burning half the shares returns half of each reserve." | pro-rata intuition for `removeLiq` | **COUNTEREXAMPLE** — `removeLiq ⟨3,3,2,0⟩ 1` pays `1·3/2 = 1`, and `2·1 = 2 < 3`: truncation leaves the missing unit in the pool. `AmmInvariants.counterexample_removeLiq_truncation` |
| A-18 | "`addLiq` preserves the pool's price ratio." | — | **COUNTEREXAMPLE** — off-ratio deposit 500000/250000 into 1M/1M moves the ratio; the cross-multiplied equality fails concretely. `AmmInvariants.counterexample_addLiq_moves_ratio` |
| A-19 | Deposit-then-withdraw roundtrip: depositing `(a0,a1)` and immediately burning the minted shares returns exactly `(a0,a1)` (or: returns ≤, with the deficit bounded by truncation dust). | natural LP accounting expectation | **OPEN** — the exact form is expected false by A-17's truncation, and the `≤` form, while plausible, was not proved: it needs a two-step inequality chaining the min-proportional mint against the pro-rata burn across the reserve update, which resisted the core-only tactic set in the time available. Not silently weakened to a proved triviality. |

## B. `Poc/Perps.lean` — paper perps desk

Definitions at the root (no namespace): `pricePnl` (L136), `fundingPnl`
(L142), `marginOf` (L146), `liqPrice` (L151), `Desk.usedMargin` (L176),
`Desk.freeMargin` (L179), `Desk.setPrice` (L182), `Desk.tick` (L186),
`Desk.openPos` (L198), `Desk.posTotalPnl` (L213), `Desk.closePos` (L222).

| # | Invariant | Relied on at | Status |
|---|-----------|--------------|--------|
| B-1 | `marginOf n lev ≤ n` for `n ≥ 0`, `lev ≥ 1` — margin never exceeds notional, which is what makes `openPos`'s free-margin check meaningful. | `marginOf` L146, used L207 | **PROVED** — `PerpsInvariants.marginOf_le` |
| B-2 | `marginOf n 1 = n` (full collateral at 1x). | L146 | **PROVED** — `PerpsInvariants.marginOf_one` |
| B-3 | Zero notional → zero price PnL; zero hours or zero rate → zero funding PnL. | L136, L142 | **PROVED** — `PerpsInvariants.pricePnl_zero_notional`, `fundingPnl_zero_hours`, `fundingPnl_zero_rate` |
| B-4 | The displayed liquidation estimate brackets the entry: long liq ≤ entry ≤ short liq (for entry ≥ 0, lev ≥ 1). | `liqPrice` L151–154, displayed in `positionLine` | **PROVED** — `PerpsInvariants.liqPrice_long_le`, `liqPrice_short_ge` |
| B-5 | `tick` never runs the clock backwards: non-positive ticks are the identity; the clock is monotone under `tick`. This is the hidden premise for `clockHours − openedHour ≥ 0` (non-negative funding hours) in `posTotalPnl`. | `Desk.tick` L186–187, `posTotalPnl` L213–219 | **PROVED** — `PerpsInvariants.tick_nonpos`, `tick_pos`, `tick_clock_mono` |
| B-6 | The empty desk has zero margin in use and the full $10,000 free. | `emptyDesk`, `accountLine` | **PROVED** — `PerpsInvariants.emptyDesk_free` |
| B-7 | After `setPrice sym …`, `market sym` returns exactly the market just fed (newest feed wins). | `Desk.setPrice` L182–184, `Desk.market` | **PROVED** — `PerpsInvariants.setPrice_market` |
| B-8 | A position with no current market contributes 0 total PnL (no crash, no invented price). | `posTotalPnl` L213–215 | **PROVED** — `PerpsInvariants.posTotalPnl_no_market` |
| B-9 | `openPos` rejects `lev < 1` and rejects non-positive notional at any valid leverage (result is an error, desk unchanged by construction of `Except`). | `openPos` L201–202 | **PROVED** — `PerpsInvariants.openPos_rejects_lev`, `openPos_rejects_notional` |
| B-10 | Fixture bookkeeping: the $1,000 long at 5x posts exactly $200 margin and advances the id counter 1 → 2; the open-at-$100 / mark-$110 / close flow realizes exactly +$100 into both balance and `realizedMicro` and leaves no positions. | `openPos` L198, `closePos` L222 (the desk's own demo/test flows) | **PROVED (concrete instances)** — `PerpsInvariants.fixture_open_bookkeeping`, `fixture_close_conservation`, by `decide` on the real functions |
| B-11 | General `closePos` conservation: whenever `closePos d id = .ok (d', total)`, `d'.balance = d.balance + total`, `d'.realized = d.realized + total`, and no position with `id` remains in `d'`. | `closePos` L222–231 | **OPEN** — the statement is a direct reading of the code and the concrete instances (B-10) check, but the general proof resisted: `closePos` is `Except` do-notation, and the market `match` sits under a bind binder, which defeats `split`/`rw`/`injection` in core Lean (no Mathlib in this repo). Recorded as open rather than restated in a weaker form. |
| B-12 | General `openPos` success bookkeeping: on `.ok`, used margin grows by exactly `marginOf notional lev`, `nextId` increments by 1, exactly one position is appended with `entry = current mark`, `openedHour = clock`. | `openPos` L198–211 | **OPEN** — same do-notation obstruction as B-11; the fixture instance is proved (B-10). |
| B-13 | "The paper balance can never go negative — isolated margin caps the loss at the margin posted." | the desk's whole risk story | **COUNTEREXAMPLE** — open $10,000 long at 1x at $100 (margin = the entire balance), then `setPrice` to **−$100** (marks are only validated `> 0` at *open* time, L205; `setPrice` L182 validates nothing), then close: realized PnL **−$20,000**, balance **−$10,000** — twice the margin posted. `PerpsInvariants.counterexample_balance_goes_negative` |
| B-14 | "A position is liquidated when the mark crosses the estimated liquidation price." | `liqPrice` is "displayed, not enforced" per the header — recorded because the estimate invites the assumption | **COUNTEREXAMPLE** — fixture long (liq estimate $80): feeding mark $50 triggers nothing; the position remains open and is closed by hand at −$500. `PerpsInvariants.counterexample_liquidation_not_enforced` |
| B-15 | "Funding PnL is antisymmetric in the funding *rate*" (the rate analogue of the file's proved side-antisymmetry). | natural extension of `fundingPnl_short_neg` | **COUNTEREXAMPLE** — the rate sits *inside* the floor division: `fundingPnl .long (−1) 1 1 = −1 · ((−1)/1000000) = −1 · (−1) = 1`, while `− fundingPnl .long 1 1 1 = −(−1 · 0) = 0`. At dust scale a funding charge appears from nowhere when the rate flips sign. The file's own sign-flip test passes only because its numbers divide exactly. `PerpsInvariants.counterexample_funding_rate_negation` |
| B-16 | "Price PnL reflects the mark move." | `pricePnl` L136 | **COUNTEREXAMPLE (degenerate, proved for all inputs)** — at `entry = 0` the formula divides by zero, which is 0 in Lean `Int`, so PnL is 0 for *every* mark and notional: `PerpsInvariants.pricePnl_entry_zero`. `openPos` keeps this unreachable (mark > 0 check, L205), but the pure function silently flattens everything. |
| B-17 | "`marginOf` returns a non-negative margin." | bare function, L146 | **COUNTEREXAMPLE** — `marginOf 100 (−2) = −50` and `marginOf 100 0 = 0` (division by zero). Only `openPos`'s `lev ≥ 1` guard keeps these out of the desk. `PerpsInvariants.counterexample_marginOf_degenerate` |
| B-18 | Funding hours are non-negative for every position in every reachable desk state. | `posTotalPnl` L218 (`clockHours − openedHour`) | **OPEN** — `tick` monotonicity is proved (B-5) and `openPos` stamps `openedHour = clock`, so the invariant holds for desks built through the command boundary; but `Desk`/`Position` are freely constructible structures, so as a statement about the *type* it is false-by-construction and as a statement about *traces* it needs an inductively defined reachability predicate that the code does not provide. |

## C. `Poc/Swap.lean` — router / quoter

`quoteExactIn` (L109), `findHi` (L119), `searchMinIn` (L130),
`quoteInForHop` (L144), `quoteExactOut` (L167), `scoreRoutes` (L181),
`bestOf` (L189), `checkSwap` (L224).

| # | Invariant | Relied on at | Status |
|---|-----------|--------------|--------|
| C-1 | `quoteExactIn` is monotone in the input amount along any path (composition of A-1). This is the premise that makes the exact-out binary search meaningful. | `quoteExactIn` L109, searched by `searchMinIn` L130 | **PROVED** — `SwapInvariants.quoteExactIn_mono` |
| C-2 | Empty path = identity; one-hop path = the AMM quote. | L109–113 | **PROVED** — `SwapInvariants.quoteExactIn_nil`, `quoteExactIn_single` (`rfl`) |
| C-3 | The demo two-hop route is token-continuous (hop 1 out = B = hop 2 in). | `pathTwoHop` | **PROVED** — `SwapInvariants.twoHop_continuous` |
| C-4 | Scoring preserves candidate count, and every scored route records the `amtIn` it was scored with. | `scoreRoutes` L181–185 | **PROVED** — `SwapInvariants.scoreRoutes_length`, `scoreRoutes_amtIn` |
| C-5 | `bestOf` returns a route whose output is maximal among the candidates, and ties keep the earlier route. | `bestOf` L189–193, header claim "pick the one with the best exact-in output" | **PROVED** — `SwapInvariants.bestOf_is_max` (via `foldl_amtOut_ge_all`), `bestOf_ge_head`, `bestOf_tie_keeps_first`, `bestOf_nil`, `bestOf_single` |
| C-6 | The guards behave as documented: pass iff non-zero ∧ in-deadline ∧ meets `minOut`, returning the quoted output; each violation yields its own error; `now = deadline` exactly is still valid (strict `>`). | `checkSwap` L224–230 | **PROVED** — `SwapInvariants.checkSwap_ok`, `checkSwap_zero`, `checkSwap_expired`, `checkSwap_slippage`, `checkSwap_at_deadline` |
| C-7 | Exact-out edges: empty path = identity; zero desired output on one hop needs zero input; asking for ≥ the whole output reserve from one hop yields `none`, never a fabricated number. | `quoteExactOut` L167, `quoteInForHop` L144–152 | **PROVED** — `SwapInvariants.quoteExactOut_nil`, `quoteExactOut_zero`, `quoteExactOut_reserve_impossible` |
| C-8 | **Exact-out roundtrip + minimality, general paths**: if `quoteExactOut path d = some req` then `quoteExactIn path req ≥ d`, and `req` is the *smallest* such input. This is the header's central promise ("the router therefore never under-charges for a promised output"). | `findHi` L119, `searchMinIn` L130, `quoteInForHop` L144, header L40–45 | **OPEN** — one blocker is now removed (monotonicity, C-1 is proved), but the full proof needs: (i) a termination/fuel-adequacy argument for `findHi`'s 128 doublings and `searchMinIn`'s 128 bisection steps over the ranges `findHi` can return (hi up to 2^128 needs all 128 steps — the margin is exact, not slack), and (ii) a loop invariant for `searchMinIn` (`quoteOut lo < desired ≤ quoteOut hi`) threaded through the recursion, per hop, then composed backwards over the path. The file's runtime tests check one instance (500 out on the two-hop route). Not restated in a weaker form. |
| C-9 | "A quote never exceeds the input amount." | a tempting caller-side sanity bound | **COUNTEREXAMPLE** — quotes are denominated in the output token: pool 100/10000 at 0 fee, 100 in quotes exactly **5000** out. `SwapInvariants.counterexample_quote_exceeds_input` |
| C-10 | "The router only quotes token-continuous paths." | the orientation convention, header L54–66 | **COUNTEREXAMPLE** — `quoteExactIn` never inspects tokens: the path [A→B hop, A→C hop] (second hop consumes A, not the B produced) composes numerically and returns exactly the manual composition of the two quotes — a meaningless number, not an error. Continuity is entirely the caller's problem. `SwapInvariants.counterexample_mismatched_path_quotes` |
| C-11 | "`bestRoute` picks the best route" for exact-*out* requests. | route selection, L181–196 | **OPEN / by-construction false as stated** — selection scores only exact-in quotes for a fixed `amtIn`; there is no exact-out scoring path in the code at all, so the claim has no referent. Recorded so the proved C-5 is not over-read. |

## D. `Poc/Airdrop.lean` — compressed-airdrop commitment

`sha256` (L133), `totalAmount` (L174), `validList` (L178),
`amountLE8` (L187), `leafHash` (L191), `pairUp` (L199),
`merkleRoot` (L216), `inclusionProof` (L241), `verifyProof` (L246).

| # | Invariant | Relied on at | Status |
|---|-----------|--------------|--------|
| D-1 | Accounting: the computed total is exactly the sum of the amounts, for *every* list (the source checks its one example list at runtime). | `totalAmount` L174–175 | **PROVED** — `AirdropInvariants.totalAmount_eq_sum` (via `foldl_total`), plus `totalAmount_append` |
| D-2 | One pairing pass never grows the Merkle level. | `pairUp` L199–202 | **PROVED** — `AirdropInvariants.pairUp_length_le` (by `pairUp.induct`) |
| D-3 | The odd-leaf rule: a lone odd leaf is promoted unchanged, not duplicated. | `pairUp` L200, header rule | **PROVED** — `AirdropInvariants.pairUp_odd_promoted` (`rfl`) |
| D-4 | Singleton behaviour: root = leaf hash; the inclusion proof is empty; the empty proof verifies. | `merkleRoot` L216, `inclusionProof` L241, `verifyProof` L246 | **PROVED** — `AirdropInvariants.merkleRoot_singleton`, `inclusionProof_singleton`, `verifyProof_singleton` |
| D-5 | The amount encoding is always exactly 8 bytes. | `amountLE8` L187–188 | **PROVED** — `AirdropInvariants.amountLE8_size` |
| D-6 | "The Merkle leaf commits to the recipient's full amount." | `leafHash` L191–192 (`amountLE8` is the only amount encoding) | **COUNTEREXAMPLE** — `amountLE8` truncates to 8 bytes: `amountLE8 0 = amountLE8 (256^8)`, so the recipients `⟨"111…1", 0⟩` and `⟨"111…1", 2^64⟩` have **identical leaf hashes and identical Merkle roots**, while their totals differ by `2^64`. The commitment binds only `amount mod 2^64`. `AirdropInvariants.amountLE8_truncates`, `counterexample_leaf_collision`, `counterexample_root_collision_total_differs` |
| D-7 | "`validList` ensures the committed amounts are the real amounts." | `validList` L178–180 checks only `amount > 0` and no duplicate addresses | **COUNTEREXAMPLE** — `validList [⟨"x", 2^64⟩] = true`, even though that list's leaf commits to amount 0 (by D-6). No upper bound against the 8-byte encoding is stated or checked anywhere. (Real token supplies are < 2^64 base units, but that bound lives nowhere in this code.) `AirdropInvariants.counterexample_validList_accepts_truncated_amount` |
| D-8 | `sha256` here equals FIPS 180-4 SHA-256 on all inputs. | `sha256` L133, everything Merkle | **OPEN** — correctness is anchored only by three runtime test vectors (empty, `"abc"`, the 56-byte two-block vector). A proof would require a spec-level equivalence argument for the compression function, schedule and padding — a formalisation project in its own right, not attempted. |
| D-9 | Inclusion proofs verify for *every* recipient list and index, and `merkleRoot`'s fuel (`rs.length`) always suffices. | `inclusionProof`/`proofGo`, `merkleRoot`/`rootGo` L216–244 | **OPEN** — the singleton case is proved (D-4) and the example list is runtime-tested for all 5 indices, but the general proof needs a simultaneous induction over `pairUp` levels relating `proofGo`'s index halving to `rootGo`'s folding, including the promoted-odd-leaf case at every level. Not attempted to completion; not weakened to the example list. |
| D-10 | `verifyProof` soundness: no leaf different from the committed one verifies against the root. | `verifyProof` L246–253 | **OPEN** — this reduces to collision resistance of the local `sha256` (D-8) plus injectivity of the hex comparison (`bytesEq` via `toHex`). Collision resistance is a cryptographic assumption, not a Lean-provable fact; the tampered-amount and wrong-root cases are runtime-tested in the source. |
| D-11 | `amountLE8` is injective on amounts `< 2^64` (the positive half of D-6). | `amountLE8` L187 | **OPEN** — expected true (the 8 bytes are the base-256 digits), but the proof needs digit-extraction/inversion lemmas (`n = Σ byteᵢ·256ⁱ` reconstruction) that were not built. Stated separately so D-6's refutation is not misread as "the encoding is useless below 2^64". |

## E. `Poc/X402.lean` — x402 pay-per-call (shape-check stub)

`jsonEscape` (L95), `challengeJson` (L104), `b64DecodeGroups` (L199),
`b64Encode` (L222), `stringField` (L270), `natField` (L276),
`payloadSignature` (L288), `buildPaymentPayload` (L301),
`validatePaymentHeader` (L338). The module header already discloses
that validation is a shape check with **no** signature verification and
**no** on-chain check; the entries below pin the consequences.

| # | Invariant | Relied on at | Status |
|---|-----------|--------------|--------|
| E-1 | The base64 alphabet tables are mutually inverse on all 64 values. | `b64Char`/`b64Val`, used by encode/decode L156–219 | **PROVED** — `X402Invariants.b64_alphabet_roundtrip` (kernel-checked computation over `List.range 64`) |
| E-2 | Every single byte round-trips through encode → decode. | `b64EncodeBytes`/`b64DecodeGroups` | **PROVED** — `X402Invariants.b64_single_byte_roundtrip` (computation over all 256 bytes), plus the concrete `b64_hello` (`"hello" → "aGVsbG8="`) |
| E-3 | Malformed base64 is rejected (length not a multiple of 4; `=` outside its structural positions), and the validator's stage-1 rejection carries the documented reason. | `b64DecodeGroups` L199, `validatePaymentHeader` L338–341 | **PROVED** — `X402Invariants.b64_rejects_malformed`, `validate_rejects_garbage` |
| E-4 | "An accepted header pays the required amount to the required payee, from the claimed payer, with a real signature." | what `validatePaymentHeader`'s name invites callers to assume | **COUNTEREXAMPLE** — a hand-written payload with `value: "1"` (required: `"10000"`), `to: "attackerWallet"` (required: `req.payTo`), `from: "attacker"`, and the one-character signature `"x"` is **ACCEPTED**: the validator compares only `x402Version`, `scheme`, `network` and the *presence* of a non-empty `payload.signature` (L348–360). Amount, payee, payer and asset are never even extracted. `X402Invariants.counterexample_wrong_amount_payee_and_signature_accepted` (payload: `craftedPayload`) |
| E-5 | "An accepted header can be consumed at most once" (replay resistance / payment idempotence). | any server serving content per validation | **COUNTEREXAMPLE** — `validatePaymentHeader` is a pure function of `(req, header)`: no state, nonce store or ledger exists in its signature, so the same header validates identically on every call, forever. `X402Invariants.counterexample_replay` |
| E-6 | "The validator reads payload fields the way a JSON parser would." | `stringField`/`natField` L270–285 are first-occurrence string search (disclosed in the header) | **COUNTEREXAMPLE** — a payload with `"network": "solana"` followed by a duplicate `"network": "base"` is ACCEPTED on the first occurrence; a last-wins JSON parser would see `"base"` and reject. Duplicate keys are neither detected nor resolved standardly. `X402Invariants.counterexample_duplicate_key_first_occurrence` |
| E-7 | "Base64 decoding is canonical: one byte string, one encoding." | `b64DecodeGroups` L199 ("strict, like Python's `validate=True`") | **COUNTEREXAMPLE** — the unused trailing bits of the final group are never checked: `"AB=="` and `"AA=="` both decode to the single byte `0`. Two distinct headers carry identical payload bytes — malleability for any header-comparing dedup. `X402Invariants.counterexample_b64_noncanonical_pad_bits` |
| E-8 | "`challengeJson` emits valid JSON for arbitrary requirement fields." | `jsonEscape` L95–100 escapes only `"` and `\` | **COUNTEREXAMPLE** — a control character passes through raw: `jsonEscape "\n" = "\n"`, so a field containing a newline yields a string literal no JSON parser accepts. `X402Invariants.counterexample_jsonEscape_control_char` — proved by `native_decide` (see note below) |
| E-9 | Base64 roundtrip for arbitrary strings: `b64DecodeString (b64Encode s) = some s`. | codec pair L199–232 | **OPEN** — proved for the alphabet (E-1), all single bytes and concrete strings (E-2); the general proof needs a 3-step induction over byte lists for `b64EncodeBytes`/`b64DecodeGroups` plus the UTF-8 roundtrip `String.fromUTF8? ∘ String.toUTF8 = some`, neither of which was completed. The demo's payload roundtrip is runtime-tested in the source. |
| E-10 | Settlement: an accepted payment actually moves funds / is verified on-chain. | the protocol's purpose | **OPEN (absent by design)** — explicitly a stub in the source (header + `paymentResponseJson`'s `"STUB-NO-ONCHAIN-TX"`). No code in this file could support the invariant; recorded so E-4/E-5 are not read as bugs *within* an otherwise-real settlement path — there is no settlement path. |

**Note on E-8's proof:** `jsonEscape` is built on `String.foldl`, whose
Lean 4.36 iterator implementation (`WellFounded.opaqueFix`) is not
kernel-reducible, so `decide` cannot evaluate it at all. That one
theorem is proved by `native_decide`, which compiles and evaluates the
function and adds the standard `Lean.ofReduceBool` axiom for that
theorem. It is the only `native_decide` in `proofs/`.

## F. `prog/` wire codecs — spec L9, L10 (packet numbers), L13

**Source-level status for all of §F: OPEN.** `prog/quic/proto.lean` and
`prog/solana/vote.lean` are workspace-memory `partial def`s over `lsc`
intrinsics (`load8`/`store8`/`bswap64`, raw workspace offsets); they are
not part of any lake library and cannot be imported from standard Lean.
Per the spec's own scoping note (`aristotle/lean-client_spec.md`,
"Implementation shape"), the properties below are proved of **pure
`Nat` specification shims** in `proofs/WireShims.lean` that restate the
source arithmetic exactly, with the gap documented in that file's
header: the shim models values, not byte layout in memory; `UInt64`
wraparound is captured by explicit range hypotheses; `wrShortVec`'s
`partial` termination is not proved. Shim-proved items are marked
PROVED (shim) — they are evidence about the *arithmetic*, not about
the shipped `prog/` code.

### F-1. QUIC varints — `Q.varLen` (proto.lean:13), `Q.putVar` (:15), `Q.getVar` (:24), `Q.vlen` (:23)

| # | Invariant | Status |
|---|-----------|--------|
| F-1a | Roundtrip: decode ∘ encode = identity on `0 … 2^62−1` (spec L9). | **PROVED (shim)** — `WireShims.varint_roundtrip` |
| F-1b | Canonicity: encode always emits the shortest form — the chosen length's capacity fits the value, and no shorter length in {1,2,4,8} fits it (spec L9). | **PROVED (shim)** — `WireShims.varLen_fits`, `varLen_minimal` |
| F-1c | The tag bits in the first byte select exactly the encoded length (`vlen` = `1 <<< (b >>> 6)` at the value level: quotient of tagged value by capacity is 0/1/2/3 by range). | **PROVED (shim)** — `WireShims.varint_tag` |
| F-1d | "The roundtrip holds for all `UInt64` values." | **COUNTEREXAMPLE (shim, faithful arithmetic)** — at `v = 2^62`: the 8-byte branch stores `v \|\|\| 0xC000000000000000` (bit 62 collides with the tag) and the reader's mask returns `v % 2^62 = 0`. RFC 9000 caps varints at `2^62−1`, but nothing in `putVar`/`varLen` checks or states the cap — a caller passing `v ≥ 2^62` silently encodes a different value. `WireShims.counterexample_varint_at_2_pow_62` |
| F-1e | "`putVar2` writes a correct 2-byte varint of its argument." (`Q.putVar2`, proto.lean:21, "for length fields patched later") | **COUNTEREXAMPLE (shim)** — `putVar2` unconditionally writes `put16 p (v \|\|\| 0x4000)`: for `v = 16384` the value's own bit 14 *is* the tag bit, the stored bits are `0x4000`, and the reader returns **0**. Correct only under the unstated precondition `v < 16384`. `WireShims.counterexample_putVar2` |
| F-1f | Byte-level roundtrip of the actual memory writes/reads (`put16`/`put32`/`store64`+`bswap64` vs `be16`/`be32`/`load64`). | **OPEN** — the shim is value-level; the big-endian byte split/reassembly in workspace memory is exactly the unmodelled step. |

### F-2. Packet-number decode — `Q.decodePn` (proto.lean:93), used by `Q.unprotect` (:105, pnLen derived :118 as `(b0 &&& 3) + 1 ∈ 1..4`)

| # | Invariant | Status |
|---|-----------|--------|
| F-2a | Congruence: the decoded packet number is congruent to the truncated value modulo the window `2^(8·pnLen)` (spec L10's core). | **PROVED (shim)** — `WireShims.decodePn_mod` (via `candOf_mod`), for any window `w > 0` and `trunc < w` |
| F-2b | Window property: the decoded number lies within half a window of `expected = largest + 1`. | **PROVED (shim), with load-bearing side conditions** — `WireShims.decodePn_window`: needs `w` even, `largest + 1 + 2w ≤ 2^62` (so the source's `cand < 2^62 − win` guard cannot block the upward adjustment) and `w ≤ expected + w/2` (so the `cand ≥ win` guard cannot block the downward one). |
| F-2c | "The window property holds unconditionally." | **COUNTEREXAMPLE (shim)** — `largest = 9`, `w = 256`, `trunc = 200`: candidate 200 is > half a window (128) above expected 10, but the downward branch is guarded by `cand ≥ win` (200 < 256), so `decodePn` returns **200**, 190 from expected. Faithful to RFC 9000 App. A — the algorithm presumes `largest` is already in the right window epoch — but the ±hwin property is conditional, and this names the guard that makes it so. `WireShims.counterexample_decodePn_window_edge` |
| F-2d | Full RFC 9000 App. A roundtrip: encoding a packet number by truncation (`pn % win` at the sender, not in this repo) and decoding recovers it, for every largest-received and window position (spec L10 as written). | **OPEN** — the shim proves congruence (F-2a) and the conditional window property (F-2b), which together give the roundtrip *when the true number is within the window of `largest`*; the spec's unquantified form additionally needs the sender-side truncation model, which lives in no file here. Source-level: OPEN per the §F preamble. |

### F-3. Shortvec / LEB128 — `SolVote.wrShortVec` (vote.lean:39–41), used at vote.lean:95 for `dlen` (vote.lean:80)

| # | Invariant | Status |
|---|-----------|--------|
| F-3a | Roundtrip: the standard LEB128 reader inverts the writer, for every value (spec L13, writer half). | **PROVED (shim)** — `WireShims.svDec_svEncF` (fuel induction), `svEnc_roundtrip` (fuel `v+1`, ample by `lt_pow_succ`) |
| F-3b | Writer canonicity: every emitted encoding is `prefix ++ [last]` with all prefix bytes ≥ 128 (continuation set) and the final byte < 128 — no overlong/trailing-zero forms are ever *emitted*. | **PROVED (shim)** — `WireShims.svEncF_canonical` |
| F-3c | "The writer's output is always a valid Solana compact-u16 (≤ 3 bytes)." | **COUNTEREXAMPLE (shim)** — the recursion has no bound: `svEnc (128^3) = [128, 128, 128, 1]`, 4 bytes. In `voteTx` the encoded value is `dlen = 46 + 12·n + (0|8) + (0|8)` (vote.lean:80), so a lockout count `n ≥ 1366` would exceed the compact-u16 range the receiving program's decoder expects. The writer checks nothing; whether protocol rules bound `n` below that is outside this code. `WireShims.counterexample_svEnc_four_bytes` |
| F-3d | "The decoder the client uses accepts no overlong forms" (spec L13, decoder half). | **OPEN (no referent in source)** — there is **no shortvec decoder anywhere in `prog/solana/`** (grep: writers only; `init.lean:55,67` even hardcode single-byte lengths 52 and 101). The invariant has nothing to attach to. At the shim level the standard LEB128 reader *does* accept overlong forms — `svDec [133, 0] = some 5 = svDec [5]` (`WireShims.counterexample_svDec_overlong`) — so canonicity-on-read is a property a decoder must add explicitly (Solana's does, via the u16 bound); it does not come from LEB128 itself. |
| F-3e | Termination of the source `wrShortVec` on all inputs. | **OPEN** — it is a `partial def` recursing on `v >>> 7`; the shim's total fuel-based writer proves the *mathematical* recursion terminates with depth ≤ digit count, but `partial def` termination in the source is by definition unchecked, and the shim-vs-source gap (§F preamble) covers exactly this. |

---

## Counts

| Status | Count |
|--------|-------|
| PROVED (source-level, `Poc.*`) | 69 theorems across the Amm/Perps/Swap/Airdrop/X402 invariant files (including auxiliary lemmas) |
| PROVED (shim-level, §F) | 12 theorems in `WireShims.lean` |
| COUNTEREXAMPLE | 26 refuted claims, witnessed by 28 checked theorems |
| OPEN | 16 entries (A-19, B-11, B-12, B-18, C-8, C-11, D-8, D-9, D-10, D-11, E-9, E-10, F-1f, F-2d, F-3d, F-3e), plus the §F source-level preamble applying to all of §F |

Verification: every file in `proofs/` was checked with
`export PATH="$HOME/.elan/bin:$PATH" && lake env lean proofs/<file>.lean`
from the repo root, exit 0. The placeholder grep over `proofs/`
(the two tactic names, run as one pattern) returns **zero** matches —
the words do not occur even in prose. No existing file was modified;
nothing was pushed.
