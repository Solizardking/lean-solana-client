import http.server, json, os, subprocess, sys, tempfile, threading
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SCRIPT = os.path.join(ROOT, "scripts", "prover_remote.py")
KEY = "lpw_testkey"

class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_POST(self):
        n = int(self.headers["Content-Length"]); body = json.loads(self.rfile.read(n))
        if self.headers.get("Authorization") != "Bearer " + KEY:
            self.send_response(401); self.end_headers(); self.wfile.write(b'{"error":"no"}'); return
        src = body["source"]
        self.send_response(200); self.end_headers()
        w = self.wfile.write
        w(b'{"type":"log","line":"hi"}\n')
        if "STREAMERR" in src: w(b'{"type":"error","error":"boom"}\n')
        elif "NORESULT" in src: pass
        else: w(json.dumps({"type":"result","kind":"verify","verified":"sorry" not in src}).encode()+b"\n")

srv = http.server.HTTPServer(("127.0.0.1", 0), H)
threading.Thread(target=srv.serve_forever, daemon=True).start()
url = "http://127.0.0.1:%d" % srv.server_port

def run(src, key=KEY, u=url):
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "a.lean"); open(f, "w").write(src)
        env = dict(os.environ, PROVER_KEY=key, PROVER_URL=u, PROVER_FILES=f, PROVER_TIMEOUT="10", PROVER_ALLOW_OUTSIDE="1")
        out = os.path.join(d, "out"); env["GITHUB_OUTPUT"] = out
        p = subprocess.run([sys.executable, "-I", SCRIPT], env=env, capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr, open(out).read() if os.path.exists(out) else ""

rc, o, out = run("theorem t : True := trivial"); assert rc == 0 and "VERIFIED" in o and "remote-verified=1" in out, o
rc, o, _ = run("theorem t : False := by sorry"); assert rc == 1 and "REJECTED" in o, o
rc, o, _ = run("x", key="wrong"); assert rc == 1 and "unauthorized" in o, o
rc, o, _ = run("STREAMERR"); assert rc == 1 and "boom" in o, o
rc, o, _ = run("NORESULT"); assert rc == 1 and "without a result" in o, o
rc, o, _ = run("x", u="http://example.com"); assert rc != 0 and "https" in o, o
rc, o, _ = run("x", u="https://user:pw@example.com"); assert rc != 0, o
assert KEY not in run("x")[1].replace("::add-mask::" + KEY, "")
print("prover_remote tests passed")
