# GitHub Marketplace checklist (Action)

The Action is listed from this public repo. Only the owner can complete the last steps.

Already in the repo
- Single root `action.yml` with `name`, `description`, `author`, `branding` (icon + color).
- README and `docs/GITHUB-ACTION.md`, a LICENSE, and a smoke workflow that exercises pass, bad path and admitted-proof (`sorry`) cases.
- `release.yml`: pushing `vX.Y.Z` moves the floating `vX` tag and drafts a release.
- Opt-in remote verdicts from prover.lean.trading via `prover-api-key` (offline by default; source is sent only when the key is set).

Owner steps (cannot be done from CI)
1. Confirm the action name is unique on Marketplace; rename in `action.yml` if taken.
2. Enable 2FA on the publishing account and accept the GitHub Marketplace Developer Agreement.
3. Push `v1.0.0`, open the drafted release, tick "Publish this Action to the GitHub Marketplace", pick categories (Continuous integration, Code quality), publish.
4. Create a LEAN Prover API key and store it as the `LEAN_PROVER_KEY` repo secret to enable the remote smoke job.

GitHub App (not the same thing): `docs/MCP-REGISTRY-PILOT.md` stages a "CLAWD Lean Verify" App. Listing an App needs an owner-registered App, a verified publisher for paid plans, support and privacy URLs, and a reviewed isolation design. Not started here.
