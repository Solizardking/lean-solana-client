# PoC apps — six Solana proof-of-concepts in pure Lean

Branch `poc-apps`. Six small applications written in standard Lean 4
against this repo's own stack and conventions (PASS/FAIL check lines,
honest numbers, limitations stated up front). The Python PoCs that used
to live in `~/workspace/poc-apps/` were the behavior spec for two of
them; these are the Lean deliverables.

Build and run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build            # also still builds lsc itself — nothing else broke
lake build poc-perps poc-x402 poc-airdrop poc-amm poc-swap poc-darkpool poc-orl
./.lake/build/bin/poc-perps demo
./.lake/build/bin/poc-x402 demo
./.lake/build/bin/poc-airdrop test
./.lake/build/bin/poc-amm
./.lake/build/bin/poc-swap
./.lake/build/bin/poc-darkpool
```

Verified 2026-11-29 on this machine: full `lake build` green, all six
binaries exit 0, check counts **14/14, 14/14, 14/14, 14/14, 9/9,
22/22** (dark pool last), and zero `sorry` anywhere under `Poc/`.

## 1. Perps paper desk — `Poc/Perps.lean`

Paper trading only: no wallets, no signing, no network. All math in
`Int` micro-units (funding in ppm/hour). One pure state machine
(`execCommand`) is shared by the stdin command mode, the scripted demo,
and the self-tests, so all three exercise the same code path.

- Commands: `price`, `open`, `positions`, `close`, `account`, plus
  `tick <hours>` (funding clock), `markets`, `reset`. With a terminal
  stdin it waits for commands; pipe commands in or run `demo`.
- **Proven** (theorems, `simp`, no `sorry`): `pricePnl_short_neg` and
  `fundingPnl_short_neg` — short PnL is exactly −long PnL, because the
  side sign is applied outside the integer division — and
  `pricePnl_flat`.
- Modeled, not live: marks enter through stdin lines. The feed
  boundary is the command stream, and the demo uses clearly-labeled
  SAMPLE marks. The web front end (below) now also pulls real
  Imperial/Phoenix market data and feeds it through that same
  boundary; the Lean binary itself still reads stdin only — the
  future in-client source is this repo's own RPC/TPU stack. Perfect
  fills at mark, funding is the current rate held flat over held
  hours (same simplification as the Python reference), liquidation
  price is a displayed estimate and is never enforced, no
  persistence between runs.

## 2. x402 pay-per-call — `Poc/X402.lean`

The x402 protocol core as pure functions + a CLI driver, mirroring the
Python PoC (`~/workspace/poc-apps/x402-api/`) message-for-message:
payment-requirements construction (scheme `exact`, network `solana`,
real USDC mint, 0.01 USDC, the Python PoC's labeled demo payTo),
challenge JSON rendering, pure-Lean base64 (strict RFC 4648), and
payload validation with the same check order and reason strings.

- Modes: `challenge`, `pay`, `verify <b64>`, `demo` (full round trip +
  negative cases: garbage header, wrong network, missing signature,
  wrong version).
- Interop evidence: the Lean `pay` header is byte-identical to the
  Python client's header for the same payload; Python headers verify
  in Lean and Lean headers pass the Python shape check.
- Modeled, not live: no HTTP listener — the CLI exchanges the exact
  messages. Settlement is a **stub**: shape-check only, no ed25519
  verification, nothing on-chain. The repo's real ed25519 lives in the
  `lsc`-compiled `prog/` stack and is not importable from standard
  Lean; that is the wiring gap. Production path is a facilitator's
  `/verify` + `/settle`. Field extraction is string-based, not a
  general JSON parser.

## 3. Compressed airdrop — `Poc/Airdrop.lean`

Everything about an airdrop that is genuinely Lean-possible today:
the recipient list, its accounting, and a Merkle commitment with
inclusion proofs — the artifact you would anchor on-chain or hand to
the Light layer.

- Pure-Lean SHA-256 (portable reference implementation; the fast one
  lives in the `lsc` `prog/` stack and is not importable here),
  anchored by the standard vectors for `""`, `"abc"`, and the 56-byte
  two-block edge — all PASS.
- 5 example recipients (placeholder addresses, never real wallets),
  amounts summing to 6,000 base units; validation rejects duplicates
  and zero amounts. Leaf = `sha256(address ‖ amountLE8)`, odd leaf
  promoted unchanged (documented rule). Root:
  `84e5ab903f37bf4f4efc56cd57087c3f316f3f8f4e44550d2e4295a5d8070eec`
  — independently recomputed in Python/hashlib and matching, so the
  root is externally correct, not merely self-consistent.
- Modes: `root`, `prove <index>`, `test`.
- Boundary, stated plainly: **no on-chain run.** Compressed-token
  creation/minting needs Light RPC + Photon validity-proof
  infrastructure, which has no Lean client today. This PoC produces
  the commitment, proofs, and accounting that layer would consume.

## 4. AMM — `Poc/Amm.lean`

Constant-product pool (`x·y=k`) in `Nat`, fee on input in bps, first
deposit mints `Nat.sqrt (a0·a1)` shares, later deposits mint
min-proportional shares, withdrawals clamp to shares held. This is
where Lean earns its keep:

- **Proven in full generality** (the build is the proof check; zero
  `sorry`):
  - `swap_k_nondecreasing` — after any swap, for any pool, direction,
    input, and fee, `r0'·r1' ≥ r0·r1`. Fees and rounding only grow k.
  - `swap_out_lt_reserve` — a swap can never drain the pool.
  - `removeLiq_le_reserves` — payouts never exceed reserves.
  - `addLiq_shares_positive` — a positive first deposit mints shares.
  - Supporting: `feeAfter_le`, `quoteOut_le`. A 3,024-case bounded
    sweep runs as a redundant executable cross-check.
- Demo shows k growing 1.000e12 → 1.210e12 across three swaps at
  30 bps — fees visibly accruing to LPs.
- Limitations: single pool, no oracle/slippage/deadline parameters,
  no minimum-liquidity lock; a degenerate non-empty pool with a zero
  reserve mints 0 shares on later deposits (Nat division by zero).
- The demo driver is `Poc.Amm.demoMain`, reached through the thin
  `Poc.AmmExe` exe root, so importing `Poc.Amm` never collides with
  another module's `main`.

## 5. Swap router — `Poc/Swap.lean`

Quotes and guards only, built on `Poc.Amm`'s fixed API. Three tokens
(A, B, C), direct and two-hop routes.

- `quoteExactIn` folds `quoteOut` hop by hop. `quoteExactOut` walks
  the path backwards and inverts each hop by search directly over
  `quoteOut`, returning the *smallest* input whose exact-in quote
  reaches the target — a true ceiling, independent of the AMM's
  internal fee rounding. Returns `none` when a hop is asked for ≥ its
  output reserve.
- Route selection picks the better of direct vs two-hop (demo: shallow
  direct pool 1,000 A → 499 C loses to two-hop 828 C; deep direct pool
  wins in the second scenario). `checkSwap` enforces min-out slippage,
  deadline, and non-zero amount, with time as a parameter — no wall
  clock.
- Tests: exact-out→exact-in round trip delivers ≥ promised, exact-out
  minimality, multi-hop = manual composition, both route scenarios,
  all three guard rejections + the accept path. 9/9.
- Boundary: execution is out of scope. A real swap would be built as
  an unsigned transaction by the client's tx layer (`prog/solana/`)
  and signed/submitted by the usual gated path — none of that happens
  here. Pool snapshots are static; no MEV/sandwich modeling.

## 6. Dark pool — `Poc/DarkPool.lean`

A model of the Dark Pool design in
`github.com/Solizardking/Dark-Pool-main` (added on branch
`poc-darkpool`): orders are committed as hashes so the ledger never
sees trade details, matching happens off-chain with price-time
priority, and settlement is gated by a check that the reveals open
the commitments. The design's TEE component (clawd-tee) is the
matcher environment boundary; here it is modeled only as state
separation — commitments and reveals live in different state
components — and no attestation is claimed.

- Commitments are `sha256(fixed-width field encoding ‖ salt)`, using
  this repo's own portable SHA-256 (from `Poc/Airdrop.lean`) standing
  in for the design's Poseidon — a labeled substitution. The encoding
  is fixed-width and **proved injective** (`preimage_inj`): a reveal
  that opens a commitment fixes id, user, side, both amounts, and
  expiry. That distinct terms hash distinctly then rests on SHA-256
  collision resistance — an assumption, stated not proved.
- Matching follows the design's Warlock engine: price-time priority
  (one cross-multiplied rate key for both sides, ties by arrival
  sequence), partial fills, execution at the maker's rate (the
  engine averages the two limit prices; the model uses the maker
  rate so the settlement inequalities stay exact — a labeled
  divergence). `sortCands_perm` / `sortCands_sorted`: the candidate
  list is the book, sorted by the priority key. `matchList_no_skip`:
  after a pass, no still-active opposite-side order left in the book
  crosses a still-active incoming order.
- Settlement is a 16-check gate (`verifyFill`) playing the
  verifier's role at model level: both reveals open both
  commitments, sides, expiry, liveness, fill bounds against both
  committed quantities, and both proportional slippage inequalities
  (the design's settlement-circuit checks, as exact Nat
  cross-products). **Proven, zero `sorry`:** `settle_conservation`
  (no base or quote created or destroyed across a settlement,
  escrow accounting and close-out refunds included),
  `settle_opens`, `verifyFill_facts`, `matchList_fills_bounded`,
  `commitOrder_conservation`, `cancelOrder_conservation`,
  `submitOrder_conservation`; end-to-end corollaries in
  `proofs/DarkPoolInvariants.lean`. Demo: 22/22 checks, including a
  750-pair matching sweep and a 750-pair settlement sweep.
- Boundary, stated plainly: **no ZK circuit is reproduced.** The
  Lean theorems verify the matching and settlement *rules* at model
  level; nothing here generates or verifies a Groth16 proof, runs
  on-chain, or attests a TEE. (The original program itself gates
  settlement on the engine authority rather than verifying pairings
  on-chain; the model's gate checks the openings, which is stricter,
  and is the point of the exercise.)
- One refactor rides along: `Poc.Airdrop`'s root `main` became
  `Poc.Airdrop.demoMain` behind a thin `Poc.AirdropExe` root (the
  `Poc.AmmExe` pattern), so `Poc.DarkPool` can import its SHA-256.
  `poc-airdrop` output is byte-identical before/after.

## 7. On-chain reinforcement learning — `Poc/Orl.lean`

The "Brave New World: Why Blockchain + AI?" essay (Zenodo DOI
10.5281/zenodo.24205980) as a Lean model, added 2026-12-05:
Consensus Learning, the ORL training loop, and the validator network
of the real `solana_ai_inference` Anchor program
(`3dLst2E3djtCSwG19mFS3REHxtZPngjyga7iYZLDL5xj`; instruction, account
and error names taken from its IDL in solana-clawd's
`registry-idl.json`). Build: `lake build poc-orl`, run
`./.lake/build/bin/poc-orl` — **22/22 checks, zero `sorry`**, full
`lake build` green (verified 2026-12-05).

- **Consensus Learning.** A `Prediction` carries only an agent id, a
  value and a confidence — no field that could carry raw data or
  model weights, by construction. The gossip filter (`kept`) drops
  predictions below a confidence floor or outside a deviation band
  around an anchor; consensus is the confidence-weighted mean.
  **Proven:** `kept_sound` (every survivor clears the floor and lies
  in the band), `consensus_le_max` / `consensus_ge_min` (the mean
  lies between the survivors' min and max), via
  `weightedSum_le_of_all_le` / `weightedSum_ge_of_all_ge`.
- **ORL loop.** `Transition` (state, action, reward, nextState) and
  an append-only replay buffer. **Proven:** append membership and
  length monotonicity, and `totalReward_append_single` (the buffer's
  reward total after an append is exactly the old total plus the new
  step's reward). A policy `Checkpoint` is committed as SHA-256 of a
  fixed-width encoding (reusing `Poc.Airdrop`'s SHA-256);
  `verifyCheckpoint_self` proves a checkpoint opens its own
  commitment.
- **Validator network.** `becomeValidator` / `submitData` /
  `rateData` model `become_validator` / `submit_data` / `rate_data`
  over `ValidatorAccount` / `DataSubmission` records with the
  program's field names (camelCased) and its gates as `none` returns:
  stake below the minimum (`InsufficientStake` 6004), score above
  100 (`InvalidQualityScore` 6000), and re-rating a validated
  submission. **Proven:** `rateData_attribution` — attribution is
  exactly `quality_score * term_reward_rate`, stored in
  `term_reward`, marked validated, `data_hash` unchanged;
  `totalAttribution_append_single` (ledger total = exact sum of
  attributions); `shareOf_le_pool` (a proportional share never
  exceeds the pool).
- Boundary, stated plainly: **no on-chain run, no training, no
  network.** Predictions-only privacy is by construction in the
  model and proves nothing about a real deployment's channels; the
  gossip anchor is a parameter, not a proved-honest party; distinct
  checkpoints having distinct commitments is SHA-256 collision
  resistance — **assumed**, as in the dark pool. `DataType` is a
  `Nat` code here, timestamps are caller-supplied `Nat` slots.

## Front ends — `poc/web/`

Each PoC has a small static front end in [`web/`](web/): one self-contained
HTML page per app plus an [`index.html`](web/index.html) linking all six.
No build step, no frameworks, no CDN — open `poc/web/index.html` in any
browser (double-click / `file://` works), or serve the folder with any
static server, e.g. `python3 -m http.server -d poc/web`.

- `perps.html` — feed sample marks, open paper longs/shorts with leverage,
  tick the funding clock, close positions. Replays the Lean demo exactly
  (SOL long closes at +$99.90). **Live data (added 2026-11-29):** a
  "Live perps data — Imperial × Phoenix" panel fetches real market
  data in-browser from Imperial's public API (no auth, CORS-open,
  read-only): Phoenix venue mid, funding (%/hr and the desk's ppm/hr),
  best bid/ask + spread, and max leverage, plus Imperial router
  platform stats (24h volume, open interest with long/short split).
  One click feeds the live Phoenix SOL/BTC marks + funding into the
  desk through the same price boundary the Lean program uses. Phoenix
  venue open interest can't be fetched from a browser (it comes from
  the Vulcan CLI), so it is shown as a clearly labeled, timestamped
  snapshot. On fetch failure the panel shows nothing rather than
  invented numbers. The desk itself is unchanged: still paper-only,
  and the JS live-data transforms were checked in node against
  recorded API payloads, including opening a position in the
  untouched desk core at a live mark.
- `x402.html` — a five-step walk through the 402 flow with the real
  challenge JSON, the exact payment payload, and the 428-char `X-PAYMENT`
  header (byte-identical to the Lean/Python PoCs), including tamper
  controls that make the stub validator reject.
- `airdrop.html` — edit the recipient list, compute the SHA-256 Merkle
  root in the browser (SubtleCrypto), generate/verify inclusion proofs,
  and flip a tamper toggle to watch verification fail. The canonical
  5-recipient example reproduces the Lean root `84e5ab90…`.
- `amm.html` — live constant-product simulator with a fee slider, a k
  readout that only grows on swaps, and an x·y=k curve plot; "Replay the
  Lean demo" reproduces the binary's six-step scenario state-for-state.
  The four proven theorems are stated on the page.
- `swap.html` — direct vs two-hop quotes on the `Poc/Swap.lean` pools
  (two-hop 828 beats direct 499 against the shallow pool; the deep pool
  flips the pick), exact-out inversion (500 C needs 561 A), and the
  slippage/deadline/zero-amount guards with their rejection strings.
- `darkpool.html` — commit → match → settle replay of the Lean demo
  with the model's real semantics in JS (SHA-256 commitments via
  SubtleCrypto, maker-rate fills, the 16-check settlement gate):
  the same five orders, the same fills (100/5000, 40/2000, 10/520),
  refunds, and totals, plus the dust-pair rejection cases and the
  proved-invariant list with its proved/assumption/not-modeled
  labels.
- `orl.html` — the consensus round from the Lean demo (five
  predictions, two Byzantine) with live anchor/band/confidence-floor
  controls, the `rate_data` attribution calculator with the >100
  rejection, and the proved-theorem list. Its JS core was checked in
  node against the Lean vectors: 8/8 (kept set, weighted sum 24200,
  consensus 100, attribution 240, share 300).

Honesty, same as the Lean side: these pages are interactive front ends
for the Lean models. The Lean binaries remain the source of truth; each
page's JS mirrors the Lean arithmetic (BigInt, truncating/floor division)
but is not itself verified. Nothing here touches a wallet or signs
anything; only `perps.html` talks to a network at all, and only for
read-only public market data (see its bullet above). The JS cores were checked in node against the Lean
test vectors — perps 25/25, x402 payload/header byte-exact, airdrop
23/23 (root + both proof vectors), AMM 44/44 (full demo sequence), swap
15/15, dark pool 17/17 (commitment hash + full demo + all five gate
rejections) — all matching.

## What's next, if these grow up

- Perps: plug the stdin feed boundary into the client's RPC layer.
- x402: an HTTP front end + facilitator `/verify`/`/settle`; bridge
  the `prog/` ed25519 into the check.
- Airdrop: a Light RPC client is the whole missing piece — big.
- AMM/Swaps: multi-pool routing and an unsigned-tx builder against
  `prog/solana/tx.lean`.
- Dark pool: a Poseidon implementation (to retire the SHA-256
  substitution), and an Aristotle trial on the packaged hardest
  theorems (`aristotle/darkpool/`).
