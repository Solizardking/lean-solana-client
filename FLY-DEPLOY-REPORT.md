# Fly deploy report — lean-validator + lean-solana-client

Run: 2026-11-29 ~15:44–16:05 EST, via the vault-credential wrapper
`~/workspace/fly-lean-validator/fly.py` (fresh `custom.flyio` surrogate
fetched in-process; nothing printed, logged, or written).

## Credential sanity — PASS (API scope)

- `fly.py auth whoami` → `588d3127-779a-507d-9436-7cad421714ea@tokens.fly.io`
  (token identity; authenticates — unlike the two earlier chat-pasted
  tokens, which whoami cleanly rejected).
- `fly.py apps list` → lean-validator `pending`, lean-solana-client
  `pending`, lean-gossip `deployed` (untouched), leveraged-prediction
  `deployed` (untouched).

## Deploy attempts — ALL BLOCKED, both builder paths, both apps

| App | Builder | Result |
| --- | --- | --- |
| lean-validator | Depot (default) | Source build completed; registry push **401** on blob HEAD (`_api.internal:5000/v2/lean-validator/blobs/sha256:38639751…`) |
| lean-validator | Legacy (`--depot=false`) | Builder fly-builder-radiant-blossom-542 started; heartbeat failed — "tunnel unavailable … probing dev-48: timed out", then "remote builder app unavailable" |
| lean-solana-client | Depot (default) | Build completed; registry push **401** on blob HEAD (`…/v2/lean-solana-client/blobs/sha256:ad73dbb3…`) |
| lean-solana-client | Legacy (`--depot=false`) | Identical builder-heartbeat failure |

No `--depot=false` retry beyond the single attempt per app; no other
credential or path was tried.

## Verification after the attempts

- `fly.py status` (both apps): **no image, no machines** — nothing has
  ever deployed. No machine ids exist to report.
- `fly.py secrets list -a lean-validator` (names only): `HELIUS_URL`,
  `LEAN_VALIDATOR_WALLET_B64`, `LEAN_VOTE_WALLET_B64` — all still
  `Staged` (they activate on first deploy). No secret was changed.
- https://lean.clawdcompute.us: **no response** (curl code 000) — the
  demo page is not served; consistent with zero deploys.
- `fly.py logs -a lean-validator`: still **401 Unauthorized** — the new
  credential cannot read logs either.
- NAT probe (`nat_test.py` via ssh console): **not runnable** — no
  machine exists.

## Vote-loop posture

Not observable live (no machine, logs 401). Nothing was funded, signed,
or sent in this run. The fail-closed posture stands exactly as verified
against the loop's code and its 2026-11-28 local run (see
`~/workspace/fly-lean-validator/README.md`): identity
Bo4AgZ7XfCTZzhBSP29DP629d7Hc4ZXR4kpr2TFvuYxL at 0 lamports → `init`
refuses ("fund first"), `run` skips ("vote account not created yet").
The moment a deploy succeeds the stack arms itself; the moment the
dev's 2.05 SOL lands, voting starts — neither has happened.

## Still blocked — the one remaining gate

The fresh vault token authenticates for API operations but its scope
does **not** cover the Depot registry push (blob HEAD 401) or log reads,
and the legacy builder's heartbeat path fails independently. Net effect
is the same wall as before. Unblock (any one):

1. An org deploy token created in the Fly dashboard, delivered
   byte-exact (vaulted as a file / via the vault — not pasted in chat),
   then `fly.py deploy -a lean-validator` and the demo deploy finish
   in one pass.
2. Or the `custom.flyio` connector's registered scope extended to cover
   the registry (`registry.fly.io` / `_api.internal:5000`) and logs.

Everything else is staged and waiting: apps, volume, secrets, DNS,
certs, entrypoint. No further code or config work is needed.
