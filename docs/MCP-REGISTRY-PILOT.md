# LEAN MCP and GitHub Checks pilot

This branch is staging only. It does not publish a listing, create an App, deploy, or grant access.

## MCP release gate

1. This manifest is for the **Lean Solana Client's existing public shipped-theorem service**. It is not a listing for the prover UI or its private API. The hosting URL must not be changed to a proxy without repeating the checks.
2. The initial probe found that the public endpoint exposed the expected tools but a real shipped-theorem check failed because Lean could not create a thread. Test the bounded Lean worker in staging and inspect the service's process/thread limits if it still fails. A successful transport handshake is insufficient.
3. Run `python3 mcp/tools/registry_smoke.py https://musebook-lean-poc.fly.dev/mcp` after a reviewed deploy. Require the known theorem to succeed and the unknown theorem to reject. Confirm no anonymous arbitrary source execution. Review every exposed tool before publication; if only a narrow catalog is intended, put it on a dedicated endpoint rather than listing an unrestricted backend.
4. After approval, publish the versioned manifest with `mcp-publisher login github` and `mcp-publisher publish`. Confirm the official MCP Registry entry before requesting [GitHub's manual onboarding](https://github.com/github/github-mcp-server/discussions/1257).
5. Keep a separate **LEAN Prover MCP** manifest draft out of publication until its dedicated Streamable HTTP endpoint initializes, discovers tools, and passes one valid source proof and rejects one invalid source proof with supported auth and isolated compute. Treat the HTTP UI and verify API as separate surfaces; never put tokens, private upstream URLs or user source in a manifest.

## GitHub App pilot

- Name: CLAWD Lean Verify. GitHub permission request for a single opted-in repository: Contents read, Pull requests read, Checks write, Metadata read. PR opened/reopened/synchronize; no push, issue, workflow or administration writes.
- Architectural boundary: validate the signed webhook, reject wrong installation/repository, deduplicate delivery, resolve the immutable PR head, and read only explicit standalone .lean paths. Validate path, type and byte limits; skip forks by default. Never execute repository scripts, Lake hooks, repo configuration or checked-out workflow steps. The verification worker is separate, has no installation key, filesystem access to the host, or outbound network; apply resource caps and discard the worker after each request. Use the prover verdict only if the approved isolation and authenticated backend contract are established.
- Report one check run on the exact head SHA: source digest, toolchain, selected theorem or file, scoped verdict, and receipt. A missing check, timeout, auth error, or unsupported import cannot pass. Never echo raw private snippets, secrets or untrusted diagnostics into public logs.
- Approval gates: owner registers the private pilot App, grants access to one selected test repo, provisions credentials via secret manager, and authorizes any deployment or external transmission of source. Verify approved, invalid, fork/skip, stale SHA, and delivery replay cases before public install. The existing Marketplace Actions remain unchanged.
- Marketplace submission follows successful pilot and owner approval: support and privacy URLs, screenshots, test instructions, exact plan terms and [GitHub listing requirements](https://docs.github.com/en/apps/github-marketplace/creating-apps-for-github-marketplace/requirements-for-listing-an-app).
