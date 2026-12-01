# Dark Pool — all-Lean PoC: build report

Date: 2026-11-29. Branch: `poc-darkpool` (local, off master `415781b`;
**not pushed**). Dev order: model the Dark-Pool-main design as another
lean-solana-client PoC, bring it live with the other five, and stage
an Aristotle/Harmonic FV package (prep only — no submission, no
credit spend, no account actions; none were made).

## 1. Design grounding — what the sources actually specify

Read from `~/workspace/dark-pool-ref/` clones of
`Solizardking/Dark-Pool-main` and `Solizardking/clawd-tee`
(read-only; the clones carry an execution-risk flag, so they were
only ever read as text — never built, run, or copied from).

**Dark-Pool-main** is an OTC dark-pool desk on Solana:

- **Commit.** The portal Poseidon-hashes the order and calls
  `CommitOnly` / `DepositAndCommit` on the `dark-pool-router`
  program (native Rust, id `5ak4NJ9GqetoLamWCdeH3gXPHUe6DXQBkazf4arxF1uZ`).
  The commitment PDA (`["commitment", order_id]`, 83 packed bytes)
  stores only `(user, orderHash, timestamp, settledAmount, status)`
  — the chain never sees trade details.
- **Commitment scheme** (`circuits/settlementMatch.circom`, Groth16):
  order = `(orderId, user, sellToken, buyToken, sellAmount,
  minBuyAmount, expiresAt)`; `h1 = Poseidon5(orderId, user,
  sellToken, buyToken, sellAmount)`, `orderHash = Poseidon3(h1,
  minBuyAmount, expiresAt)`.
- **Match.** The Warlock engine (Go) matches off-chain with
  **price-time priority** (candidate SQL: sells by min price ASC,
  then arrival ASC; buys by max price DESC, then arrival ASC),
  supports partial fills (`min` of remainings), and executes at the
  average of the two limit prices clamped into both orders'
  variance bands.
- **Prove.** The circuit attests: both commitments match the
  on-chain hashes; tokens cross-match; neither order expired; no
  overfill (`fill + settledSoFar ≤ sellAmount`); and both
  proportional slippage inequalities
  (`counterFill · sellAmount ≥ fill · minBuyAmount`, both sides).
- **Settle.** The engine authority calls `ProveAndSettle` /
  `MarkFullySettled`. The program's own comment states the honest
  caveat: *"On SVM we do not run BN128 groth16 pairing; engine
  authority is the gate"* — proof bytes are accepted, not verified
  on-chain.
- **TEE receipts.** The WD-TEE adapter issues a receipt per private
  message (receipt id, attestation-report hash, and — when
  anchored — a link to a clawd-tee `TeeProofV2` PDA).

**clawd-tee** is the trust substrate for that off-chain path: a
TEE-bound inference/attestation gateway whose Ed25519 receipts and
attestation-report hashes anchor to a Pinocchio `TeeProofV2`
proof-storage program on Solana. In Dark Pool it is the
*replaceable confidential/attestation provider* for the matcher
environment. In this PoC it is modeled **only** as that boundary
(commitment state vs reveal state separation, plus a receipt
record); no attestation is implemented or claimed in Lean.

## 2. What was modeled — `Poc/DarkPool.lean` (2,510 lines, 88 theorems)

One market (base/quote), `Nat` arithmetic throughout, in the other
PoCs' style (doc header with Model / PROVEN / Limitations, demo
driver as `demoMain` behind a thin exe root).

- **Orders** are the circuit's order plus matcher bookkeeping:
  `(id, user, side, sellAmt, minBuy, expiresAt, seq, filledSell,
  filledBuy)`. A sell offers `sellAmt` base demanding ≥ `minBuy`
  quote in total; a buy offers `sellAmt` quote (budget) demanding
  ≥ `minBuy` base. Limit rates stay as exact cross-products.
- **Commitments**: `commitOf o salt = sha256(encodeOrder o salt)` —
  fixed-width encoding (five LE64 fields, one side byte, one LE64
  expiry, raw salt), using the repo's own portable SHA-256 from
  `Poc/Airdrop.lean`. **Labeled substitution:** SHA-256 stands in
  for the design's Poseidon.
- **Matching**: `sortCands` orders candidates by one priority key
  for both sides (`candLe`: cross-multiplied limit rate, ties by
  arrival `seq`); `matchStep`/`matchList` walk in order with
  partial fills at the **maker's rate** (`quoteAt`, ceiling for a
  sell maker, floor for a buy maker). **Labeled divergence:**
  Warlock executes at the average of the two limit prices; the
  model uses the maker rate so the settlement inequalities are
  exact.
- **Settlement**: `verifyFill` is a 16-check gate playing the
  verifier's role at model level — sides, commitment statuses,
  user binding, **both reveals opening both commitments**
  (`bytesEq (commitOf o salt) = stored hash`), expiry, positivity,
  both fill bounds, both slippage inequalities. `settle` applies
  fills, finalizes exhausted orders with close-out refunds of the
  unspent sell leg, updates commitment `settledSell`/status, and
  appends a `Receipt` whose `batchHash` is a plain SHA-256 digest
  of the fill tuple (the model's stand-in for the TEE receipt —
  a digest, not an attestation).
- **Submission**: `submitOrder` = commit → propose fills via the
  matcher → `applyFills`, where every proposal is **re-verified by
  `settle`** against current state and skipped if stale/invalid.
  The soundness story is that the matcher is untrusted: proposals
  are hints, the gate decides.

One refactor rides along: `Poc.Airdrop`'s root `main` became
`Poc.Airdrop.demoMain` behind a thin `Poc.AirdropExe` root (the
existing `Poc.AmmExe` pattern), so `Poc.DarkPool` can import its
SHA-256 without a root-`main` collision. `poc-airdrop` output is
byte-identical before/after (verified by diff).

## 3. Theorems — proved / assumption / not modeled

All kernel-checked by `lake build`, **zero `sorry`, zero
`native_decide`** in `Poc/DarkPool.lean` and
`proofs/DarkPoolInvariants.lean` (the only grep hits for those
tokens are doc comments saying so).

**PROVED** (headline set; 88 theorems in the module + 3 corollaries):

- `settle_conservation` — settlement creates/destroys no base or
  quote (free + escrow totals, refunds included). Composed:
  `settle₂_conservation`, `applyFills_conservation`,
  `commitOrder_conservation`, `cancelOrder_conservation`,
  `submitOrder_conservation`.
- `settle_opens` — a successful settlement implies both stored
  reveals hash to exactly the stored commitment hashes.
- `verifyFill_facts`, `matchList_fills_bounded`, `matchStep_spec`
  — fills are positive, never exceed either side's committed
  quantity, and satisfy both slippage inequalities.
- Price-time priority, in the form the model supports:
  `sortCands_perm` (candidate list is a permutation of the book),
  `sortCands_sorted` (sorted by the priority key),
  `matchList_no_skip` (after a pass, no still-active opposite-side
  order left in the book crosses a still-active incoming order),
  composed end-to-end as `pipeline_no_skip` in
  `proofs/DarkPoolInvariants.lean`.
- `preimage_inj` — the commitment encoding is injective: a reveal
  opening a commitment fixes id, user, side, both amounts, expiry,
  and the salt bytes. Contrapositive:
  `distinct_terms_distinct_preimage` (proofs file).
- `settle_invariant` — resting-order well-formedness is preserved.

**ASSUMPTION (stated, not proved):** distinct committed terms have
distinct commitment *hashes* — `preimage_inj` composed with SHA-256
collision resistance, the same assumption the production design
makes about Poseidon.

**NOT MODELED / NOT CLAIMED:** the Groth16 circuit (nothing here
generates or verifies a ZK proof — the Lean theorems verify the
matching/settlement *rules* at model level); TEE attestation
(boundary only); on-chain execution (no Solana program is run);
Warlock's average-price execution and variance bands (maker-rate
execution instead, labeled); multi-market books (one base/quote
market).

## 4. Tests and verification

- `lake build` — clean (26 jobs; only pre-existing deprecation
  warnings).
- `lake exe poc-darkpool` — **22/22 checks, RESULT: PASS**:
  the five-order demo scenario with exact balances/fills/refunds
  (100/5000, 40/2000, 10/520; refunds 1000/480; totals 190 base /
  9000 quote at every step), cancel refund, all five settlement-gate
  rejections on the dust pair (buyer-slippage break, overfill,
  expiry, wrong reveal — plus the exact cross settling), the
  commitment-binding instance, a **750-pair matching sweep**
  (proposed fills positive/bounded/exhaustive, both orientations)
  and a **750-pair settlement sweep** (every accepted proposal
  conserves both totals).
- All six PoC exes run green: perps 14/14, x402 14/14, airdrop
  14/14 (output byte-identical to pre-refactor), amm 14/14, swap
  9/9, darkpool 22/22.
- Existing bench suites (`tests/run_*.sh`, `run_quic_interop`
  excluded per standing precedent): **see §7** — results recorded
  there exactly as run.
- `proofs/DarkPoolInvariants.lean` — elaborates clean via
  `lake env lean`.
- Web JS mirror checked in node against the Lean vectors: **17/17**
  (including the o1 commitment hash
  `5ab2a19f89314bd1b7b837917f911d851f37b5c7c57a81109a54300ac3287aa8`,
  the full demo state-for-state, and all five gate rejections).

## 5. Live

- Page: `poc/web/darkpool.html` (worked commit → match → settle
  replay with the model's real semantics, dust-pair gate
  playground, invariant list with proved/assumption/not-modeled
  labels); `poc/web/index.html` gained the sixth card.
- Deployed via the established gateway bundle-patch route:
  `~/workspace/musebook-ai-gateway/deploy_lean_darkpool_page.py`
  (fetch-live-first, pristine backups
  `backup-live-*-before-lean-darkpool-page-2026-11-29.*`, hard
  abort unless 44 bindings, explicit plain_text + keep_bindings +
  keep_assets, invertible transform, `node --check`, read-back
  assertions). Result: PUT 200, new live version
  `35aab8b5-a028-4ee0-bf3c-7b68652bd10c`, **bindings 44→44
  identical**, exactly `worker.js` changed (+49,680 bytes: index
  literal swap ×3 routes, two darkpool entries, hero button text).
- Verified live (curl): `https://clawdcompute.us/lean/poc/darkpool`,
  `/lean/poc/darkpool.html`, `/lean/poc`, `/lean/poc/` all **200 and
  byte-identical** to the repo files; the other five PoC routes
  (`perps`, `x402`, `airdrop`, `amm`, `swap`) also **200 and
  byte-identical** — no regressions. (An earlier urllib pass showed
  corrupted bodies from this VM's known egress stalls;
  curl verification is the reliable read and is what is reported.)

## 6. FV readiness — `aristotle/darkpool/` (prep only)

- `darkpool_spec.md` — properties **D1–D10**, each grounded in real
  Lean functions: D1–D6, D8 PROVED HERE; D7 ASSUMPTION (SHA-256
  collision resistance); D9 (batch-atomic settlement) and D10
  (Poseidon variant) OPEN.
- `DarkPoolAristotle.lean` — self-contained proof-API trial file
  (490 lines): the genuine SHA-256 (verbatim from
  `Poc/Airdrop.lean`) + all model definitions (mechanically
  extracted; declaration-level diff confirms completeness) + the
  seven hardest theorems as `sorry` targets T1–T7
  (`preimage_inj`, `verifyFill_facts`, `settle_conservation`,
  `matchList_fills_bounded`, `matchList_no_skip`,
  `sortCands_sorted`, `submitOrder_conservation`). Elaborates with
  exactly 7 sorry warnings, no errors. All seven are already
  proved in the shipped module — the trial would measure
  re-derivation.
- `README.md` — the two routes (Aristotle proof API: open now for
  Lean files; Harmonic codebase track: C/Rust/Verilog only today,
  Lean announced as returning — package is Harmonic-ready), the
  first-trial contents, and open scope questions (real-vs-opaque
  SHA-256 in the trial file; the L-series' `partial def` question
  **does not apply** — the model is purely structural; credits
  remain the dev's call).
- **No submission, no account actions, no credit spend.**

## 7. Bench suites

All 13 suites that were run **PASS** (`tests/run_*.sh`;
`run_quic_interop` excluded per the standing precedent from the
prior full run): arrays, closures, ed25519, effects, gossip, init,
p2_crypto, quic, sha, simd, switch, tower, vote — identical to the
pre-branch baseline (13 suites PASS). `Lsc` and `tests/` are
untouched by this branch.

Two invocation-environment traps were hit and diagnosed during the
run, recorded here so they are not mistaken for regressions: the
suite scripts assume `lean` on PATH (bench.sh exports
`~/.elan/bin`; without it `lsc` fails with "could not execute
external process 'lean'" and every build-mode suite fails at its
build step), and this shell had `PYTHONNOUSERSITE=1`, which hides
the PyNaCl/libsodium oracles and fakes failures in the crypto
cross-check suites (ed25519, p2_crypto) — bench.sh unsets it for
exactly this reason. With the bench.sh environment, both suites
pass in full (ed25519 7/7 incl. verifyStrict vs libsodium;
p2_crypto 9/9).

## 8. Files

New: `Poc/DarkPool.lean`, `Poc/DarkPoolExe.lean`,
`Poc/AirdropExe.lean`, `proofs/DarkPoolInvariants.lean`,
`poc/web/darkpool.html`, `aristotle/darkpool/{README.md,
darkpool_spec.md, DarkPoolAristotle.lean}`, this report.
Modified: `Poc/Airdrop.lean` (main → demoMain refactor only),
`lakefile.lean` (poc-airdrop root via AirdropExe; new poc-darkpool
exe), `poc/README.md` (§6 + six-PoC updates), `poc/web/index.html`
(sixth card). Gateway: `deploy_lean_darkpool_page.py` + its two
backup files in `~/workspace/musebook-ai-gateway/`.
Nothing pushed; `slim-prove-speed` untouched.
