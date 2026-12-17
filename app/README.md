# CLAWD Lean Verify (GitHub App scaffold)

Staged for review per `docs/MCP-REGISTRY-PILOT.md`. Nothing here is registered, deployed or listed.

Permissions to request (single opted-in repo): Contents read, Pull requests read, Checks write, Metadata read. Events: pull_request.

Behavior: verifies the HMAC signature, rejects the wrong installation or repository, dedupes deliveries, pins the PR head SHA, skips forks, reads only server-configured `.lean` paths (`APP_REPOS`), never runs repo scripts or config, and reports one check run. Timeout, auth error, missing or oversize file, or prover error is `failure`, never `success`.

Still required before any public install: owner registers a private pilot App; the prover call runs in an isolated worker with no installation key; durable delivery dedupe (this scaffold's is in-memory); secrets via a secret manager; support and privacy URLs; user consent to send source to the prover.

Run tests: `python3 -I tests/prover/app_test.py`
