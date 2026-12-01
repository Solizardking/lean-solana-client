# RWA PoC — Solana RWAs & tokenized equities (Sunrise × Backpack) in Lean (2026-12-01)

Dev ask (2026-12-01 ~12:27 EST): look into adding Solana RWAs and
tokenized equities — Sunrise and Backpack — into the Lean prover /
Lean client, and make a proof of concept for it.

## What was built

Branch `poc-rwa-equities` (off master 415781b) in lean-solana-client,
developed in a fresh worktree (`~/workspace/lean-rwa-wt`) so the main
checkout's uncommitted work was untouched. Committed on the branch;
not pushed, not deployed.

- `Poc/Rwa.lean` — 576 lines, standalone (no imports from other Poc
  modules). Three layers:
  - **Layer A — issuer fingerprint.** `MintRecord` (Token-2022 flag,
    six authorities, display + metadata names); `isSunriseIssued` =
    Token-2022 ∧ all six authorities (freeze, metadata update,
    permanent delegate, metadata pointer, pausable,
    confidential-transfer) = the Sunrise issuer ∧ metadata name =
    `"<Name> - Backpack Securities"`. The real issuer wallet
    `2cVYpagTt7ZGc3mmTXBa7fAznUtx5DUu6aCq8uVDaf4a` is in the header;
    in-model pubkeys are `Nat` ids per repo convention.
  - **Layer B — backing & lifecycle.** `Equity` (ticker, names,
    mint, Backpack perp symbol, custody, supply in micro-units,
    paused); law `Backed : supply ≤ custody` (1 token = 1 share
    claim). `depositCustody`, `mintTokens` (none if paused or
    supply+n > custody), `redeem` (none if paused or n > supply;
    drops BOTH custody and supply by n), `split` (none if k = 0;
    scales both by k); `Holding` + `transferOk` (unpaused ∧
    unfrozen ∧ within balance).
  - **Layer C — deviation + quote gate.** Prices in `Nat`
    micro-USDC; `deviationBps` = |spot−mark|·10000/mark (0 if mark
    = 0); `flagged` = deviation over threshold; `acceptQuote` =
    fingerprint ∧ unpaused ∧ backed ∧ not flagged, against the
    fixed `issuerId`.
  - Registry demo data: five real assets — AAPL / NVDA / TSLA /
    SPY / QQQ with their real Sunrise mints and Backpack perp
    symbols (the fleet's original verified five of 93).
  - Demo driver `Poc.Rwa.demoMain`: fingerprint pass (Sunrise) /
    fail (xStocks-style freeze mismatch), deposit → mint →
    over-custody mint rejected → redeem → 2:1 split → pause blocks
    mint, deviation on labeled SAMPLE price pairs (0 bps equal;
    416 bps flagged over 100), quote gate accept/reject.
- `Poc/RwaExe.lean` — thin exe root (AttestationsExe pattern).
- `lakefile.lean` — appended `lean_exe «poc-rwa»` (after `poc-swap`,
  the last PoC exe on master; poc-attestations exists only in the
  main checkout's uncommitted tree, not on master).
- `poc/web/rwa.html` — static explainer in attestations.html's
  style (honesty banner, three layer sections, theorem list with
  PROVED / NOT MODELED tags, five-asset registry table with real
  mints, the binary's actual demo transcript) + a card in
  `poc/web/index.html`.
- `poc/README.md` — new section 6 with build/run commands and the
  verified counts.

## Sources

- `~/workspace/sun-dashboard/worker.src.js` header (fleet source of
  record): issuance by Backpack Securities via Sunrise; the
  six-authority + metadata-name fingerprint; 93 mints verified
  on-chain 2026-11-24 via Helius RPC; xStocks mints fail the
  fingerprint and are excluded; Sunrise developer API launched
  2026-11-16 (docs.sunrise.xyz), base URL/auth not publicly
  verified, adapter returns "awaiting key" until a key is bound.
- Backpack skill (`local-backpack`): Backpack Exchange public
  read-only market data at api.backpack.exchange; authenticated
  trading NOT enabled; Sunrise assets may carry a
  `"<TICKER>.US_USDC_PERP"` perp symbol.

## Theorems (16, all kernel-checked, zero sorry)

Layer A: `issued_facts`, `issued_freeze`,
`not_issued_of_freeze_mismatch`, `not_issued_of_not_token2022`.
Layer B: `mint_supply_le_custody`, `mint_preserves_backed`,
`redeem_preserves_backed`, `redeem_headroom_invariant`
((custody−n)−(supply−n) = custody−supply), `deposit_preserves_backed`,
`split_preserves_backed`, `mint_paused_none`, `redeem_too_much_none`.
Layer C: `deviationBps_self`, `flagged_sound`,
`not_flagged_of_within`, `acceptQuote_facts`.

## Verification

- `lake build poc-rwa` exit 0.
- Full `lake build` exit 0 (26 jobs, ~2 min) — nothing else broke.
- `./.lake/build/bin/poc-rwa`: **23/23 checks PASS, RESULT: PASS,
  exit 0**. Scenario values: deposit 1,000,000 custody → mint
  400,000 (backed) → mint 700,000 rejected → redeem 150,000
  (custody 850,000 / supply 250,000, headroom 600,000 unchanged) →
  split 2:1 (1,700,000 / 500,000) → pause blocks mint; SAMPLE
  deviation 0 bps (equal) and 416 bps (250,000,000 vs 240,000,000
  micro-USDC, flagged at 100); quote gate accepts the good case,
  rejects flagged / non-Sunrise / paused.
- `grep -rn "sorry\|admit\|native_decide" Poc/Rwa.lean` — clean.
- `grep -c "^theorem" Poc/Rwa.lean` — 16.

## Honest limits

- Custody is modeled, not read from any custodian; the theorems
  prove the accounting preserves backing, not that any real
  custodian holds any real shares.
- No live prices anywhere — demo prices are labeled SAMPLE.
- No Sunrise API execution: adapter posture "awaiting key", base
  URL unverified, no key bound. No Backpack authenticated trading.
- A tokenized equity here is a claim model — nothing about legal
  title, dividends, or voting rights.
- `deviationBps` with mark = 0 reads 0 (no data), stated in the
  docstring; a caller must treat a zero mark as missing, not as
  agreement.
- No on-chain run; nothing signed or submitted; registry mints are
  data, never read from chain by the model.

## Open

- Not deployed to clawdcompute.us/lean/poc/rwa — page is staged in
  poc/web/ and would ship via the usual gateway bundle patch, on
  the dev's word (note: the live index there also carries the
  darkpool/attestations cards from uncommitted work; a deploy
  should reconcile against live, per the bundle-patch flow).
- Branch committed locally, unpushed — dev's call, like
  poc-darkpool / poc-attestations.
