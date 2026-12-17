"""HTTP entry + GitHub API client for the CLAWD Lean Verify App scaffold.

Env: APP_WEBHOOK_SECRET, APP_ID, APP_PRIVATE_KEY_PATH, APP_INSTALLATION_ID,
APP_REPOS ('owner/repo=path1,path2;owner/repo2=path'), PROVER_KEY, PROVER_URL.
Needs the `openssl` binary for the RS256 App JWT. Not deployed; owner registers the App.
"""
import base64, json, os, subprocess, sys, time, urllib.request
from http.server import BaseHTTPRequestHandler, HTTPServer
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "scripts"))
import clawd_app, prover_remote
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import durable, isolated

API = "https://api.github.com"


def b64(b):
    return base64.urlsafe_b64encode(b).rstrip(b"=")


def app_jwt(app_id, key_path):
    head = b64(json.dumps({"alg": "RS256", "typ": "JWT"}).encode())
    now = int(time.time())
    body = b64(json.dumps({"iat": now - 30, "exp": now + 480, "iss": app_id}).encode())
    sig = subprocess.run(["openssl", "dgst", "-sha256", "-sign", key_path], input=head + b"." + body, capture_output=True, check=True).stdout
    return (head + b"." + body + b"." + b64(sig)).decode()


class GH:
    def __init__(self, app_id, key_path, installation_id):
        self.a, self.k, self.i = app_id, key_path, installation_id

    def _req(self, method, path, token, body=None):
        r = urllib.request.Request(API + path, method=method, data=json.dumps(body).encode() if body else None,
                                   headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json", "User-Agent": "clawd-lean-verify"})
        with urllib.request.urlopen(r, timeout=30) as resp:
            return json.loads(resp.read() or b"{}")

    def token(self):
        return self._req("POST", "/app/installations/%d/access_tokens" % self.i, app_jwt(self.a, self.k))["token"]

    def get_file(self, repo, path, sha):
        try:
            j = self._req("GET", "/repos/%s/contents/%s?ref=%s" % (repo, path, sha), self.token())
            return base64.b64decode(j["content"]) if j.get("encoding") == "base64" else None
        except Exception:
            return None

    def create_check(self, repo, sha, conclusion, title, summary):
        self._req("POST", "/repos/%s/check-runs" % repo, self.token(), {
            "name": "CLAWD Lean Verify", "head_sha": sha, "status": "completed", "conclusion": conclusion,
            "output": {"title": title, "summary": summary}})


def parse_repos(s):
    return {r.strip(): [p.strip() for p in ps.split(",") if p.strip()] for r, _, ps in (x.partition("=") for x in s.split(";") if x.strip())}


def main():
    cfg = {"installation_id": int(os.environ["APP_INSTALLATION_ID"]), "repos": parse_repos(os.environ["APP_REPOS"]), "toolchain": "leanprover/lean4:v4.36.0"}
    secret = os.environ["APP_WEBHOOK_SECRET"]
    gh = GH(os.environ["APP_ID"], os.environ["APP_PRIVATE_KEY_PATH"], cfg["installation_id"])
    prover_remote.check_url(os.environ.get("PROVER_URL", "https://prover.lean.trading"))
    prover_env = {k: os.environ[k] for k in isolated.ALLOWED if k in os.environ}
    assert "PROVER_KEY" in prover_env, "PROVER_KEY required"
    for k in isolated.ALLOWED:  # the server process itself never keeps the prover key
        if k == "PROVER_KEY":
            os.environ.pop(k, None)
    prover = lambda src: isolated.verify(src, parent_env=prover_env)
    dedupe = durable.DurableDedupe(os.environ.get("APP_DB_PATH", "deliveries.sqlite"))

    class H(BaseHTTPRequestHandler):
        def log_message(self, *a): pass
        def do_POST(self):
            n = int(self.headers.get("Content-Length", 0))
            if n > 1_000_000:
                self.send_response(413); self.end_headers(); return
            body = self.rfile.read(n)
            if not clawd_app.valid_signature(secret, body, self.headers.get("X-Hub-Signature-256")):
                self.send_response(401); self.end_headers(); return
            out = clawd_app.handle(self.headers.get("X-GitHub-Event"), json.loads(body), self.headers.get("X-GitHub-Delivery"), cfg, gh, prover, dedupe)
            self.send_response(202); self.end_headers(); self.wfile.write(out.encode())

    HTTPServer(("0.0.0.0", int(os.environ.get("PORT", "8080"))), H).serve_forever()


if __name__ == "__main__":
    main()
