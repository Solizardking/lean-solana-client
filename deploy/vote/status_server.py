#!/usr/bin/env python3
"""Read-only status sidecar for the vote loop (stdlib only), private network only.

  GET /healthz        200 while the vote loop process is alive
  GET /status.json    `vote_loop.py status` parsed (cached 45 s so it costs at most ~1 RPC burst/min),
                      whether the loop process is running, and the dry-run/live mode.
It exposes public keys only (identity / vote account pubkeys, balances, vote-state). No secret is read
or printed. There is no [http_service] in fly.toml: User-facing service name is SolanaOS. The Fly app / private DNS stay
musebook-validator / musebook-validator.internal:8080.
"""
import json, os, socket, subprocess, sys, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

PORT = int(os.environ.get("STATUS_PORT", "8080"))
CACHE_S = 45
_cache = {"t": 0, "v": None}
T0 = time.time()


def loop_running():
    for pid in os.listdir("/proc"):
        if pid.isdigit():
            try:
                cmd = open(f"/proc/{pid}/cmdline", "rb").read().split(b"\0")
            except OSError:
                continue
            if any(c.endswith(b"vote_loop.py") for c in cmd) and b"status" not in cmd:
                return True
    return False


def parse(out):
    d = {}
    for line in out.splitlines():
        if ":" in line:
            k, v = line.split(":", 1)
            d[k.strip().replace(" ", "_")] = v.strip()
    return d


def status():
    now = time.time()
    if _cache["v"] is not None and now - _cache["t"] < CACHE_S:
        return _cache["v"]
    v = {"name": "SolanaOS", "service": "SolanaOS",
         "fly_app": "musebook-validator",  # app name and DNS are unchanged
         "mode": "live" if os.environ.get("LEAN_VOTE_LIVE") == "1" else "dry-run",
         "fly_machine": os.environ.get("FLY_MACHINE_ID"), "sidecar_uptime_s": int(now - T0),
         "vote_loop_running": loop_running(), "rpc_fallback_configured": bool(os.environ.get("RPC_URL"))}
    try:
        p = subprocess.run([sys.executable, "/app/scripts/vote_loop.py", "status"], capture_output=True, text=True, timeout=40, cwd="/app")
        v["status_exit"] = p.returncode
        if p.returncode == 0:
            v["chain"] = parse(p.stdout)
        else:
            v["chain_error"] = (p.stdout + p.stderr).strip()[-200:]
    except Exception as e:
        v["chain_error"] = type(e).__name__
    v["now_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    _cache.update(t=now, v=v)
    return v


class H(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    def log_message(self, *a):
        pass
    def _send(self, code, obj):
        b = json.dumps(obj).encode()
        self.send_response(code); self.send_header("content-type", "application/json"); self.send_header("content-length", str(len(b))); self.end_headers()
        if self.command != "HEAD": self.wfile.write(b)
    def do_HEAD(self): self.do_GET()
    def do_GET(self):
        p = self.path.split("?")[0]
        if p == "/healthz":
            r = loop_running()
            return self._send(200 if r else 503, {"ok": r, "vote_loop_running": r})
        if p in ("/status", "/status.json", "/"):
            return self._send(200, status())
        self._send(404, {"error": "not found"})


class Srv(ThreadingHTTPServer):
    address_family = socket.AF_INET6
    daemon_threads = True
    def server_bind(self):
        self.socket.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 0)
        super().server_bind()


if __name__ == "__main__":
    Srv(("::", PORT), H).serve_forever()
