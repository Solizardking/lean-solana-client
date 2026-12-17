import os, sys, tempfile, time, importlib.util, http.server, threading, json
HERE = os.path.dirname(os.path.abspath(__file__)); APP = os.path.join(HERE, "..", "..", "app")
sys.path.insert(0, APP)
import durable, isolated

# durable dedupe: atomic, persistent, expiring
with tempfile.TemporaryDirectory() as d:
    db = os.path.join(d, "x.sqlite")
    a = durable.DurableDedupe(db)
    assert a.first_time("d1") and not a.first_time("d1") and not a.first_time("")
    b = durable.DurableDedupe(db)                      # simulated restart
    assert not b.first_time("d1") and b.first_time("d2")
    c = durable.DurableDedupe(db, ttl=0); time.sleep(0.01); assert c.first_time("d1")

# env scrubbing: secrets never reach the worker
env = isolated.child_env({"APP_WEBHOOK_SECRET": "w", "APP_PRIVATE_KEY_PATH": "/k", "GITHUB_TOKEN": "t", "PROVER_KEY": "p", "PROVER_URL": "u", "HOME": "/h"})
assert set(env) == {"PROVER_KEY", "PROVER_URL", "PATH", "PYTHONDONTWRITEBYTECODE", "LANG"}, env

# mock prover
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_POST(self):
        src = json.loads(self.rfile.read(int(self.headers["Content-Length"])))["source"]
        self.send_response(200); self.end_headers()
        self.wfile.write(json.dumps({"type": "result", "verified": "sorry" not in src}).encode() + b"\n")
srv = http.server.HTTPServer(("127.0.0.1", 0), H); threading.Thread(target=srv.serve_forever, daemon=True).start()
penv = {"PROVER_KEY": "k", "PROVER_URL": "http://127.0.0.1:%d" % srv.server_port, "PROVER_TIMEOUT": "10"}
assert isolated.verify("theorem t : True := trivial", penv) is True
assert isolated.verify("theorem t : False := by sorry", penv) is False

def expect_fail(fn):
    try: fn()
    except Exception: return
    raise AssertionError("expected failure")
expect_fail(lambda: isolated.verify("x" * (isolated.MAX + 1), penv))            # oversize
expect_fail(lambda: isolated.verify("x", {"PROVER_KEY": "k", "PROVER_URL": "http://127.0.0.1:1", "PROVER_TIMEOUT": "3"}))  # unreachable
expect_fail(lambda: isolated.verify("x", {"PROVER_KEY": "k", "PROVER_URL": "http://evil.example.com"}))  # non-https rejected in worker

with tempfile.TemporaryDirectory() as d:                  # hang -> killed on timeout; garbage output -> error
    hang = os.path.join(d, "hang.py"); open(hang, "w").write("import time; time.sleep(60)")
    junk = os.path.join(d, "junk.py"); open(junk, "w").write("print('{\"verified\": \"yes\"}')")
    t = time.time(); expect_fail(lambda: isolated.verify("x", penv, timeout=2, worker=hang)); assert time.time() - t < 10
    expect_fail(lambda: isolated.verify("x", penv, worker=junk))
    leak = os.path.join(d, "leak.py"); open(leak, "w").write("import os,sys;print(sorted(os.environ));sys.exit(0)")
    expect_fail(lambda: isolated.verify("x", {"APP_WEBHOOK_SECRET": "s", **penv}, worker=leak))  # also not valid JSON
print("isolation tests passed")
