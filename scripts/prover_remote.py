#!/usr/bin/env python3
"""Verify standalone Lean files against a LEAN Prover service (prover.lean.trading API).

Opt-in only: the caller must supply an API key. Source files are sent to the
service named by PROVER_URL. Stdlib only. The key is read from the environment,
never from argv, and is never printed.

Contract used (POST /v1/verify): JSON {source, project} with a Bearer key; the
response is NDJSON events, ending with {"type":"result","kind":"verify","verified":bool,...}.
"""
import hashlib, json, os, sys, urllib.error, urllib.parse, urllib.request

MAX_BYTES = 256 * 1024


def check_url(url):
    p = urllib.parse.urlparse(url)
    loopback = p.hostname in ("127.0.0.1", "localhost", "::1")
    if p.scheme != "https" and not (p.scheme == "http" and loopback):
        raise SystemExit("prover-url must be https (http only for loopback)")
    if p.username or p.password or not p.hostname:
        raise SystemExit("prover-url must not contain credentials")
    return url.rstrip("/")


def parse_stream(lines):
    """Return the final result event, or raise ValueError."""
    result = None
    for raw in lines:
        raw = raw.strip()
        if not raw:
            continue
        try:
            ev = json.loads(raw)
        except ValueError:
            continue
        if not isinstance(ev, dict):
            continue
        if ev.get("type") == "error":
            raise ValueError("prover error: " + str(ev.get("error", "unknown"))[:200])
        if ev.get("type") == "result":
            result = ev
    if result is None:
        raise ValueError("prover stream ended without a result")
    return result


def verify_one(base, key, project, source, timeout):
    body = json.dumps({"source": source, "project": project}).encode()
    req = urllib.request.Request(
        base + "/v1/verify", data=body, method="POST",
        headers={"Content-Type": "application/json", "Authorization": "Bearer " + key,
                 "User-Agent": "clawd-lean-solana-verify"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return parse_stream(l.decode("utf-8", "replace") for l in resp)
    except urllib.error.HTTPError as e:
        msg = {401: "unauthorized (check prover-api-key)", 429: "prover busy, retry later"}.get(e.code, "HTTP %d" % e.code)
        raise ValueError(msg)
    except urllib.error.URLError as e:
        raise ValueError("network error: %s" % e.reason)


def main():
    key = os.environ.get("PROVER_KEY", "")
    if not key:
        raise SystemExit("PROVER_KEY is empty")
    print("::add-mask::" + key)
    base = check_url(os.environ.get("PROVER_URL", "https://prover.lean.trading"))
    project = os.environ.get("PROVER_PROJECT", "core")
    if project not in ("core", "mathlib"):
        raise SystemExit("prover-project must be 'core' or 'mathlib'")
    timeout = int(os.environ.get("PROVER_TIMEOUT", "600"))
    files = [f for f in os.environ.get("PROVER_FILES", "").split("\n") if f.strip()]
    rows, failed = [], 0
    ws = os.path.realpath(os.environ.get("GITHUB_WORKSPACE", os.getcwd()))
    for path in files:
        path = path.strip().rstrip("\r")
        full = os.path.realpath(path if os.path.isabs(path) else os.path.join(ws, path))
        if not full.startswith(ws + os.sep) and os.environ.get("PROVER_ALLOW_OUTSIDE") != "1":
            raise SystemExit("proof path escapes the workspace: %s" % path)
        data = open(full, "rb").read()
        digest = hashlib.sha256(data).hexdigest()
        if len(data) > MAX_BYTES:
            rows.append((path, digest, "REJECTED", "file exceeds %d bytes" % MAX_BYTES)); failed += 1; continue
        try:
            res = verify_one(base, key, project, data.decode("utf-8"), timeout)
            ok = res.get("verified") is True
            rows.append((path, digest, "VERIFIED" if ok else "REJECTED", "" if ok else "kernel rejected the source"))
            failed += 0 if ok else 1
        except ValueError as e:
            rows.append((path, digest, "ERROR", str(e))); failed += 1
    for path, digest, status, note in rows:
        print("%s %s sha256=%s %s" % (status, path, digest[:16], note))
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as f:
            f.write("### LEAN Prover remote verdicts\n\n| File | Verdict | sha256 | Note |\n|---|---|---|---|\n")
            for path, digest, status, note in rows:
                f.write("| `%s` | %s | `%s` | %s |\n" % (path, status, digest[:16], note))
            f.write("\nA remote verdict is the prover service's answer, scoped to the listed source digest. It is not a Solana program audit.\n")
    out = os.environ.get("GITHUB_OUTPUT")
    if out:
        with open(out, "a") as f:
            f.write("remote-verified=%d\n" % (len(rows) - failed))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
