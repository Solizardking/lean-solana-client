# /lean ↔ solana-lean connect — report (2026-11-29)

**Result: DONE and live-verified.** https://clawdcompute.us/lean now carries a
"solana-lean — community SVM rewrite" section whose latest-commits and
open-issues lists stream live from the public GitHub API for
Solizardking/solana-lean, with every item linking back to GitHub.

## Recon findings

- The /lean page is NOT served from the lean-solana-client repo or the
  (down) Railway demo host. It is an inline template literal
  (`LEAN_PAGE_HTML`) inside `worker.js` of the Cloudflare Worker
  `musebook-ai-gateway`, behind the `/lean` GET route gated on
  COMPUTE_HOSTS. Its established deploy route is the gateway bundle-patch
  flow (same as deploy_lean_poc_pages.py / deploy_lean_perps_live.py):
  fetch live → pristine backups → anchored invertible transform →
  PUT with explicit plain_text bindings + keep_bindings + keep_assets →
  read-back assertions. This change followed that flow exactly.
- The page had no existing <script> and no CSP header; the perps PoC page
  already fetches cross-origin client-side on this host, so an inline
  script + fetch to api.github.com fits the existing pattern.

## What changed

- New script: `~/workspace/musebook-ai-gateway/deploy_lean_solana_lean.py`
  (dry-run default, `--confirm` to PUT, same hard-abort discipline).
- Transform: ONE anchored insert into worker.js — the new section placed
  immediately before the /lean page footer (after "Key numbers"), anchored
  on the footer span (occurs exactly once in the live worker). Nothing else
  on the page was touched. Patch asserted invertible before PUT.
- Section contents (page's own design language: sec-head, card, grid2,
  btn btn-ghost + dot):
  - One short paragraph on what solana-lean is + the community ask.
  - "Latest commits" list (`id="sl-commits"`) and "Open issues" list
    (`id="sl-issues"`), populated client-side from
    `api.github.com/repos/Solizardking/solana-lean/commits?per_page=5` and
    `/issues?state=open&per_page=5`. Issues response filters out
    `pull_request` entries. Titles/messages are HTML-escaped before
    insertion; each item links to its GitHub page; a ghost button links
    to the repo.
  - Failure handling: any fetch error / non-200 / no-fetch environment
    swaps the list for a "view on GitHub ↗" fallback line; empty lists
    show a "be the first" line. No auth token — public unauthenticated
    API only (CORS `Access-Control-Allow-Origin: *` confirmed).
  - Template-literal safety: the injected text contains no backticks, no
    `${`, and no backslashes (uses `String.fromCharCode(10)` instead of
    a `\n` literal), so it cannot break the surrounding LEAN_PAGE_HTML
    template literal. The deploy script asserts this.

## Deploy evidence

- Live version before: `1e78592e-b26f-4917-8e37-071d5572165b`
- Live version after: `4edf2863-eb5a-4202-8651-017da7a8a801` (deployment
  `4edf2863eb5a42028651017da7a8a801`, PUT status 200)
- Bindings: version binding inventory IDENTICAL 44 → 44 (names + types);
  plain_text values identical; settings bindings IDENTICAL 44; compat
  date/flags unchanged (2025-06-01, nodejs_compat).
- Multipart parts: 24 before/after; read-back diff = exactly `worker.js`.
  worker.js 9,354,872 → 9,358,646 bytes (+3,774). `node --check` passed.
- Pristine pre-change backups:
  `backup-live-multipart-before-lean-solana-lean-2026-11-29.txt` and
  `backup-live-worker-before-lean-solana-lean-2026-11-29.js`
  (in ~/workspace/musebook-ai-gateway/).

## Verification

- GitHub API (unauthenticated, from this host): commits endpoint returns
  the repo's real 2 commits (2011618 "Founding content…", 0d60904
  "Initial commit"); issues endpoint returns exactly the 6 open issues
  #1–#6, none of them PRs.
- Headless render test: the exact <script> shipped in the page was
  extracted from the patched worker and executed in Node against a stub
  DOM fed with the real API payloads — it rendered both commits and
  issues #6–#2 with correct links, short SHAs, dates, and numbering.
- Live page: fetched https://clawdcompute.us/lean after deploy — all
  section markers present in served bytes (heading, both list ids,
  api.github.com/repos/ URL, repo link, "Live from GitHub"), section
  ordered after "Key numbers" and before the footer, and the rest of the
  page (Phase tracker, PoC apps button, Key numbers) intact.

## Gaps / notes

- Repo-side homepage link: SKIPPED. The GitHub connector's tool list has
  no repository-settings/homepage update tool (only create_repository,
  fork_repository, create_or_update_file, etc.), and the legacy gh_api
  credential 401s (not used, per instructions). If wanted, the dev can
  set the repo's website field to https://clawdcompute.us/lean in the
  GitHub UI (About → Edit) — one manual step, not done here.
- Unauthenticated GitHub API is rate-limited per visitor IP (60/hr);
  heavy traffic from one IP could trip the fallback line, which still
  links out to GitHub — by design, never a broken-looking section.
