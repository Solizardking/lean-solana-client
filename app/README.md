# CLAWD Lean Verify (GitHub App scaffold)

Staged for review per `docs/MCP-REGISTRY-PILOT.md`. Nothing here is registered, deployed or listed.

Permissions to request (single opted-in repo): Contents read, Pull requests read, Checks write, Metadata read. Events: pull_request.

Behavior: verifies the HMAC signature, rejects the wrong installation or repository, dedupes deliveries, pins the PR head SHA, skips forks, reads only server-configured `.lean` paths (`APP_REPOS`), never runs repo scripts or config, and reports one check run. Timeout, auth error, missing or oversize file, or prover error is `failure`, never `success`.

Isolation (`app/isolated.py`, `app/worker.py`): each prover call runs in a disposable child process: `python -I`, empty temp cwd, env limited to `PROVER_KEY/URL/PROJECT/TIMEOUT` (never the webhook secret, App key or installation token), CPU, memory, file-size and fd limits, own session, killed on timeout, output strictly validated. The server process drops `PROVER_KEY` from its own environment. This is process-level isolation only: the worker still has network access (it must reach the prover). For production add container-level controls: read-only root filesystem, non-root user, egress allowed only to the prover host, and no mounts of the App key. Not provided or tested here.

Durable dedupe (`app/durable.py`): SQLite (`APP_DB_PATH`), atomic insert, 7-day expiry, survives restarts. Single-node only; use a shared store if you run several replicas.

Still required before any public install: owner registers a private pilot App; container-level egress and filesystem controls (above); secrets via a secret manager; support and privacy URLs; user consent to send source to the prover.

Run tests: `python3 -I tests/prover/app_test.py` and `python3 -I tests/prover/isolation_test.py`
