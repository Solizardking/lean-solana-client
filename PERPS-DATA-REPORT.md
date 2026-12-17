# Perps PoC × live Imperial + Phoenix data — report

**Date:** 2026-11-29 · **Status: DONE — wired, deployed, and verified live.**
**Page:** https://clawdcompute.us/lean/poc/perps · **Repo:** lean-solana-client
master `415781b` (pushed, ls-remote verified) · **Gateway:** musebook-ai-gateway
version `1e78592e` (was `39bff98f`), bindings 44 → 44 identical, only
`worker.js` changed.

## What the perps PoC was before

`poc/web/perps.html` was a fully self-contained static page: the desk's marks
were prefilled SAMPLE values (SOL $100.00, BTC $60000.00, funding 10 ppm/hr)
or user-typed, and its banner stated it talked to no network. The Lean model
(`Poc/Perps.lean`) takes market data through exactly one boundary —
`price <SYM> <markMicro> <fundingPpmPerHour>` lines — so the honest way to
give it real data is to feed real marks through that same boundary.

## What each source actually serves (verified by live reads, 2026-11-29 ~19:27–19:36Z)

### Imperial — public HTTP API, no auth, CORS `access-control-allow-origin: *`
Base `https://api.imperial.space/api/v1`. Because CORS is open, the static
page fetches these directly from the visitor's browser — no proxy, no keys.

| Endpoint | What it serves | Sample live read (19:29Z) |
|---|---|---|
| `/phoenix/mark-prices` | Phoenix venue mid per symbol + per-row `fetchedAt` | SOL 72.235 · BTC 60,387 · ETH 1,668 |
| `/funding-rates` | Per-venue funding, **percent per hour** (long/short legs) | Phoenix SOL 0.000702%/hr · BTC 0.001251%/hr · ETH 0.001259%/hr |
| `/phoenix/depth` | Phoenix order-book snapshots (bids/asks, size in base) | SOL 72.23 × 96.93 / 72.24 × 58.0, 118×112 levels |
| `/phoenix/markets` | Phoenix market metadata (orderbook PDA, fees, max leverage) | max lev SOL 25x · BTC 40x · ETH 25x |
| `/stats/markets?period=24h` | Imperial router platform stats per symbol: 24h volume USD, OI USD with long/short split, traders, positions | SOL vol $2,016,239 · OI $70,224 (L $38,733 / S $31,491) · BTC OI $599,016 |
| `/mark-prices`, `/phoenix/volumes` | Per-venue marks; Phoenix rows w/ mark + funding + 24h change | `/phoenix/volumes` OI/volume fields are **0.0 (unpopulated)** for the majors — not used, not displayed |

Notes: Imperial's `/mark-prices` currently populates only the Phoenix leg
for SOL/BTC/ETH (source `phoenix_orderbook_ws`) — so "Imperial mark" and
"Phoenix mid" are the same feed family right now, and the page labels them
as such instead of pretending they are independent. `/stats/markets` OI is
Imperial-platform OI across routed venues (byVenue volume was
Armada-dominated at read time), labeled "Imperial router — all routed
venues", never as Phoenix OI.

### Phoenix — direct via the Vulcan CLI (`phx.py`, the perps goal's verified leg)
Read-only, no wallet touched. `market ticker <SYM>` serves mark, mid,
oracle, open interest (**base units**), funding rate (fraction/hr), 24h
volume USD, 24h change. `market orderbook <SYM>` serves the book.
`market funding-rates` is NOT_IMPLEMENTED in phx.py — per-symbol funding
comes from the ticker.

**Cross-check, Imperial's Phoenix feed vs Vulcan direct (reads ~1–3 min apart):**

| | Vulcan (19:30:30Z) | Imperial Phoenix feed (19:29–19:30Z) |
|---|---|---|
| SOL mid | 72.215 | 72.235 |
| BTC mid | 60,367.5 | 60,387 |
| SOL funding | 9.69 ppm/hr | 6.9–7.0 ppm/hr |
| BTC funding | 12.43 ppm/hr | 12.50 ppm/hr |
| ETH funding | 12.59 ppm/hr | 12.59 ppm/hr |

Marks agree within ~0.03%, BTC/ETH funding within ~0.1 ppm. SOL funding
differs by ~2.8 ppm — same sign, same size; the feeds sample different
instants/bases. Both are shown for what they are (the snapshot note on the
page carries the Vulcan figures); neither was massaged to match.

## What was wired where

All changes are in `poc/web/perps.html` (+ `poc/README.md` docs); the desk's
verified-mirror core JS is **byte-identical** to before, and `Poc/Perps.lean`
is untouched.

1. **New "Live perps data — Imperial × Phoenix" panel** (auto-loads on page
   open, Refresh button):
   - *Phoenix venue table* (SOL/BTC/ETH): mid, funding %/hr, funding
     converted to the desk's integer ppm/hr (1% = 10,000 ppm, rounded),
     best bid/ask, spread, max leverage, per-row data-as-of time.
   - *Imperial router table*: 24h volume, open interest with long/short
     split, trader and position counts.
   - *Phoenix OI snapshot box*: venue OI from the Vulcan read of
     2026-11-29 19:30 UTC (SOL 33,807.03 SOL ≈ $2.44M · BTC 43.8637 BTC
     ≈ $2.65M · ETH 320.536 ETH ≈ $0.53M; venue 24h volume SOL $3,434,404 ·
     BTC $5,691,504 · ETH $1,173,868) — labeled **snapshot, not live**,
     because a browser cannot run the Vulcan CLI.
   - Status line states source, fetch time, and read-only nature. On any
     fetch failure the panel shows an "unavailable" message and **no
     numbers** — nothing is baked in as a fake fallback.
2. **"Feed live Phoenix marks into the desk" button**: takes the live SOL
   and BTC rows, converts mid → micro-unit input text and funding %/hr →
   ppm/hr, writes them into the desk's existing price-feed inputs, and runs
   the desk's normal feed path (which re-marks open paper positions and
   logs the feed). This is the Lean model's own `price` boundary, fed with
   real venue data. ETH is display-only (the desk has SOL/BTC feeds).
3. Banner and hints updated to describe the live panel accurately; the
   paper-only / no-wallet / no-signing / no-orders framing is unchanged.

## Verification

- **Transforms in node** against recorded real API payloads: row extraction,
  ppm conversion (0.000702% → 7, 0.001251% → 13, 0.001259% → 13), and
  price→micro conversion (72.235 → `72.235000` / 72235000) all correct; the
  untouched desk core opened a $1,000 SOL long at the live mark through the
  same code path the button uses (entry 72235000 micro; the desk's own
  cent-truncating formatter displays $72.23).
- **Syntax**: all 4 inline script blocks pass `node --check`; desk CORE
  block byte-identical to git HEAD (diff-verified).
- **Local serve**: page served from `poc/web/` renders the panel, all
  element ids referenced by JS exist exactly once.
- **Deploy**: `~/workspace/musebook-ai-gateway/deploy_lean_perps_live.py`
  (new; same discipline as `deploy_lean_poc_pages.py` — fetch-live-first,
  pristine backups `backup-live-*-before-lean-perps-live-2026-11-29.*`,
  explicit plain_text + keep_bindings + keep_assets, 44-binding hard
  abort). Dry run clean (old perps literal found exactly 2×, patch
  invertible, node --check on the patched worker). `--confirm` PUT 200 →
  version `1e78592e`; binding inventory and settings verified identical;
  read-back shows only `worker.js` changed.
- **Live page**: `https://clawdcompute.us/lean/poc/perps` is **byte-identical**
  to the repo file (35,257 bytes, `cmp` clean); all content markers present
  (panel title, `PerpsLive`, snapshot figures, feed button). Sibling pages
  (/lean/poc/ index, /lean/poc/amm) verified unchanged by markers.
- **Live data still flowing** at 19:36Z (what the page renders now):
  SOL mid 72.165 · 7 ppm/hr, BTC 60,407.5 · 12 ppm/hr, ETH 1,667.9 · 13 ppm/hr.
- **Repo**: commit `415781b` (perps.html + poc/README.md only) pushed via
  ssh.github.com:443 + socat; `ls-remote` confirms master == `415781b6`.

## Honest gaps

- **Phoenix venue OI is a snapshot**, refreshed only when someone re-reads
  Vulcan and updates the page. Everything else on the panel is live
  per-visit. A small server-side refresher (cron → KV → page fetch) could
  make OI live-ish; not built — the gateway route serves only the baked
  page today.
- **The Lean binary itself still reads stdin.** The wiring feeds the web
  front end's JS mirror of the desk (same boundary, same integer math,
  core byte-untouched and node-checked against the Lean vectors
  previously). Feeding the actual `poc-perps` binary from a live source
  is the known next step (a tiny driver piping Imperial/Phoenix reads
  into its stdin) — not done here.
- **Funding conversion rounds** venue %/hr to integer ppm/hr because the
  Lean model is integer-only; the page shows both figures so the rounding
  (≤0.5 ppm) is visible.
- **Imperial `/phoenix/volumes` OI/volume fields are unpopulated (0.0)** —
  excluded rather than displayed.
- The page depends on Imperial's public API being up and CORS-open at
  visit time; if it is down, the panel degrades to an honest
  "unavailable" and the paper desk still works with manual/demo marks.
- lean.clawdcompute.us (the repo's own demo host) is still down at the
  Railway edge — unrelated to this change; the gateway copy is the live
  one, same as for the original PoC deploy.
