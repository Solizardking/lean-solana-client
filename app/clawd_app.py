"""CLAWD Lean Verify: GitHub App webhook core (stdlib only, scaffold for review).

Boundaries (from docs/MCP-REGISTRY-PILOT.md): validate the signed webhook, reject
wrong installation/repository, dedupe deliveries, pin the immutable PR head SHA,
read only explicit server-configured standalone .lean paths, skip forks, never
execute repo content. A missing check, timeout, auth error or unsupported input
is never a pass. The prover verdict is used only through the authenticated API.
"""
import hashlib, hmac, json, threading, time

MAX_BYTES = 256 * 1024
ACTIONS = {"opened", "reopened", "synchronize"}


def valid_signature(secret, body, header):
    if not secret or not header or not header.startswith("sha256="):
        return False
    want = "sha256=" + hmac.new(secret.encode(), body, hashlib.sha256).hexdigest()
    return hmac.compare_digest(want, header)


class Dedupe:
    def __init__(self, ttl=3600):
        self.ttl, self.seen, self.lock = ttl, {}, threading.Lock()

    def first_time(self, delivery_id):
        now = time.time()
        with self.lock:
            self.seen = {k: t for k, t in self.seen.items() if now - t < self.ttl}
            if not delivery_id or delivery_id in self.seen:
                return False
            self.seen[delivery_id] = now
            return True


def check_conclusion(rows):
    """rows: [(path, sha256, verdict)]. Only all-VERIFIED passes."""
    if not rows:
        return "failure"
    return "success" if all(v == "VERIFIED" for _, _, v in rows) else "failure"


def render(rows, toolchain):
    lines = ["| File | Verdict | sha256 |", "|---|---|---|"]
    lines += ["| `%s` | %s | `%s` |" % (p, v, d[:16]) for p, d, v in rows]
    lines.append("\nToolchain: %s. A verdict is scoped to the listed source digest; it is not a program audit." % toolchain)
    return "\n".join(lines)


def handle(event, payload, delivery_id, cfg, gh, prover, dedupe):
    """cfg: {installation_id:int, repos:{'owner/name':[paths]}, toolchain:str}.
    gh.get_file(repo, path, sha)->bytes|None; gh.create_check(repo, sha, conclusion, title, summary).
    prover(source)->True|False, raising on any error. Returns a status string."""
    if event != "pull_request":
        return "ignored: event"
    if payload.get("action") not in ACTIONS:
        return "ignored: action"
    if (payload.get("installation") or {}).get("id") != cfg["installation_id"]:
        return "rejected: installation"
    repo = (payload.get("repository") or {}).get("full_name")
    paths = cfg["repos"].get(repo)
    if not paths:
        return "rejected: repository"
    pr = payload.get("pull_request") or {}
    head = pr.get("head") or {}
    sha = head.get("sha", "")
    if len(sha) != 40 or any(c not in "0123456789abcdef" for c in sha):
        return "rejected: sha"
    if (head.get("repo") or {}).get("full_name") != repo:
        return "skipped: fork"
    if not dedupe.first_time(delivery_id):
        return "skipped: replay"
    rows = []
    for path in paths:
        data = gh.get_file(repo, path, sha)
        if data is None or len(data) > MAX_BYTES:
            rows.append((path, "0" * 64, "UNSUPPORTED"))
            continue
        digest = hashlib.sha256(data).hexdigest()
        try:
            ok = prover(data.decode("utf-8"))
            rows.append((path, digest, "VERIFIED" if ok else "REJECTED"))
        except Exception:
            rows.append((path, digest, "ERROR"))
    conclusion = check_conclusion(rows)
    gh.create_check(repo, sha, conclusion, "CLAWD Lean Verify: " + conclusion, render(rows, cfg["toolchain"]))
    return conclusion
