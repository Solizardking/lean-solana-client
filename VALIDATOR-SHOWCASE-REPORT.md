# Validator Showcase — clawdcompute.us/lean — Report

**Date:** 2026-11-29 (~15:40 EST) · **Order:** showcase the Lean voting client on the site, bigger and prouder, built to get attention — honestly (status ARMING, not voting).
**Method:** gateway bundle patch only (never from source), following the 2026-11-29 precedent scripts (`deploy_lean_poc_pages.py`, `deploy_lean_solana_lean.py`).

## What was added

### 1. "The voting client" showcase section on /lean
- Inserted into `LEAN_PAGE_HTML` **immediately after the hero** (`</header>` + 13 bytes) and before the "Plain English" section — the first section on the page.
- Highlight treatment in the page's existing design language: purple-tinted gradient card (`#3d2a66` border, `#17102a → #101018` gradient), kicker "The endgame — mainnet votes, cast by a theorem prover", sec-head status tag **"Status: ARMING"**.
- Content: all-Lean validator client; Lean 4 end to end; no Rust in the vote path; votes over Helius HTTPS RPC (not gossip); kernel-checked invariants as the differentiator; truncated identity / vote-account lines with commission 100%; primary CTA button to /lean/validator + ghost button to github.com/Solizardking/solana-lean.
- Plus one additive hero CTA ghost button: "The voting client — road to first vote ↗" (after the existing PoC apps button). No existing section was restyled, moved, or rewritten.

### 2. Dedicated page at /lean/validator
- New GET route (`/lean/validator`, `/lean/validator/`, `/lean/validator.html`), gated on `COMPUTE_HOSTS` exactly like `/lean` and `/lean/poc/*`, serving the page as a JSON-encoded string literal (PoC-pages precedent). Page source kept at `~/workspace/musebook-ai-gateway/lean-validator-page.html` for future edits.
- Contents: hero with status banner; **live on-chain status panel**; validator identity + vote account cards with Solscan links; **"Road to the first vote" checklist** (Client built ✓ / Validator staged ✓ / Deploy ○ / Funding — 2.05 SOL ○ / First vote ○); "Why a Lean voter matters" (client diversity + proofs-not-tests); links to github.com/Solizardking/solana-lean, the lean-solana-client repo, and /lean.
- **Live reads, client-side in the visitor's browser** against `https://api.mainnet-beta.solana.com` (CORS-enabled public RPC): `getSlot` → network slot; `getBalance` → identity balance in SOL; `getVoteAccounts` → matches votePubkey `9QG7ytLN…` across current + delinquent sets (renders "Not created yet", or Created / last vote slot / activated stake if it ever appears; the status line flips to "STATUS: VOTING" only if the chain reports a last vote > 0). 15s abort timeout per call; on any failure the panel keeps the true static snapshot and the note says so.

## Claims discipline
- Proof language is limited to what the repo already claims publicly: byte-exact VoteStateUpdate + signed vote tx with repo-verified signature, vectors 3/3 (`PHASE5-VOTING.md`); invariant theorems machine-checked under `proofs/` with zero sorry (verified in-repo today: `proofs/AmmInvariants.lean`, 24 theorems, 0 `sorry`). No proof counts were invented for the voting client itself; copy says the voting client "is held to the same standard."
- On-chain ground truth at build time (public RPC, 2026-11-29 ~20:35 UTC): identity balance **0 lamports**; vote account `getAccountInfo` → **null (not created)**; network slot **475,495,090**. The page's static fallback matches this exactly.

## Gateway facts
- Script: `~/workspace/musebook-ai-gateway/deploy_lean_validator_showcase.py` (dry-run default; ran dry, then `--confirm`).
- Pristine backups: `backup-live-multipart-before-lean-validator-showcase-2026-11-29.txt`, `backup-live-worker-before-lean-validator-showcase-2026-11-29.js`.
- Gateway version: **4edf2863-eb5a-4202-8651-017da7a8a801 → 52af4908-fdfa-4c32-b533-0b03b0dc0324**.
- Bindings: **44 → 44, inventory identical** (name+type sets equal, plain_text values equal, settings bindings equal; asserted in-script post-PUT). keep_bindings + keep_assets carried as in precedent scripts.
- worker.js: 9,358,646 → 9,379,489 bytes (+20,843). Read-back confirms **exactly one part changed: worker.js**. Transform asserted invertible; `node --check` passed pre-PUT.

## Live verification (served bytes, clawdcompute.us, after deploy)
- `GET /lean` → **200**, 27,107 → **29,082 bytes**. Showcase marker `<!-- VOTING CLIENT -->` present once, positioned after the hero close and before Plain English; "Status: ARMING" present; `href="/lean/validator"` ×2 (hero button + section CTA); pre-existing solana-lean section and PoC button intact; the phrase "live voting" appears **nowhere** on the page.
- `GET /lean/validator` → **200**, 17,816 bytes, **byte-identical** to the source page file. Full identity and vote-account pubkeys present (×2 each: card + Solscan link), "STATUS: ARMING", checklist, `getVoteAccounts` + `api.mainnet-beta.solana.com` live-read code, "Not created yet" fallback all present. (Before deploy this URL returned 404.)
- Regressions: `GET /lean/poc/` → 200; `GET /` → 200.
- Not verified from this VM: actual in-browser rendering / the browser-side RPC fetch executing (no browser here). The fetch code is defensive (per-call timeout, per-call failure isolation, static fallback), and the same client-side pattern already runs live on the /lean solana-lean section (GitHub API) and the perps PoC page.

## Exact status copy used

**/lean showcase section (verbatim):**
> The voting client — Status: ARMING
> The endgame — mainnet votes, cast by a theorem prover
> Every client that votes on Solana is written in Rust or C. This one votes in Lean 4.
> The all-Lean client is being aimed at the one job that matters: casting real mainnet votes. The vote path is Lean end to end — byte-exact vote encoding against Agave's format, ed25519 signing by the repo's own crypto, no Rust anywhere in it — and votes travel over Helius HTTPS RPC, not gossip. The correctness bar is the one this repo already ships: invariants stated as theorems and checked by the Lean kernel — the standard behind the machine-checked invariant theorems under proofs/ (zero sorry). It has not voted yet: the client is built, the validator is staged on Fly, and two gates remain — the deploy and a 2.05 SOL funding. Both are tracked in public, with the on-chain numbers read live.
> identity  Bo4AgZ7X…TFvuYxL · vote acct 9QG7ytLN…79Xt4ZH7 · commission 100%

**/lean/validator status copy (verbatim):**
> STATUS: ARMING
> The client is built and the validator is staged. Two gates remain — the deploy and a 2.05 SOL funding. Nothing here is dressed up: when the chain says otherwise, this page will too.
> Badge: ◐ Not voting — yet
> Lede: "…It has not voted yet. This page tracks the road in public — the checklist below, and the on-chain numbers read live from mainnet."
> Live-panel fallback note: "Reading live from Solana mainnet… if the read fails, the snapshot stands: identity at 0 SOL, vote account not yet created, status ARMING."
> Checklist states: Client built ✓ · Validator staged ✓ · Deploy ○ Pending · Funding — 2.05 SOL ○ Pending · First vote ○ Pending.

## Not done (by design / per rules)
- No tweets or social posts. No changes to the solana-lean GitHub repo. No restyle of existing /lean sections.
- The two real-world gates are unchanged by this showcase: Fly deploy still needs the dev's fresh token (vault), and the 2.05 SOL funding is still the dev's step. The page turns those into the public story instead of hiding them — the checklist and live panel update themselves from the chain when either gate closes.
