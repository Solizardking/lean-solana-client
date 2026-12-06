#!/usr/bin/env python3
"""Minimal read-only HTTP status sidecar for the gossip capture (stdlib only).

Does NOT touch the UDP capture: it only reads the files gossip_capture.py already writes
(EVIDENCE_DIR/evidence-*.json and gossip-*.log) and serves them.
  GET /healthz           200 {"ok":true,...} (capture_running = log updated in the last 60 s)
  GET /status, /status.json   advertised endpoint, latest counters (pkts, pongs, nodes, ...), milestones
Listens on [::]:8080 (reachable on musebook-gossip.internal:8080 and, via fly services, on 443).
"""
import glob, json, os, re, socket, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

EVID = os.environ.get("EVIDENCE_DIR", "/app/evidence")
PORT = int(os.environ.get("STATUS_PORT", "8080"))
T0 = time.time()
LINE = re.compile(r"^t=(\d+)s (.*)$")


def newest(pattern):
    fs = glob.glob(os.path.join(EVID, pattern))
    return max(fs, key=os.path.getmtime) if fs else None


def tail(path, n=16384):
    with open(path, "rb") as f:
        f.seek(0, 2)
        f.seek(max(0, f.tell() - n))
        return f.read().decode("utf-8", "replace")


def snapshot():
    out = {"service": "musebook-gossip", "now_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
           "sidecar_uptime_s": int(time.time() - T0), "fly_machine": os.environ.get("FLY_MACHINE_ID"),
           "git_commit": os.environ.get("GIT_COMMIT") or None}
    ev = newest("evidence-*.json")
    if ev:
        try:
            d = json.load(open(ev))
            out["capture"] = {k: d.get(k) for k in ("cluster", "entrypoint", "entrypoint_source", "advertised", "bind", "shred_version",
                                                    "started_utc", "ended_utc", "warnings", "milestones", "binary_sha256")}
            out["advertise_ip"] = (d.get("advertised") or "").split(":")[0] or None
            out["preflight"] = d.get("preflight")
        except Exception as e:
            out["capture_error"] = f"{type(e).__name__}"
    lg = newest("gossip-*.log")
    last = None
    if lg:
        age = time.time() - os.path.getmtime(lg)
        out["log_age_s"] = round(age, 1)
        for line in reversed(tail(lg).splitlines()):
            m = LINE.match(line.strip())
            if m:
                kv = dict(p.split("=", 1) for p in m.group(2).split() if "=" in p)
                last = {"t_s": int(m.group(1))}
                for k, v in kv.items():
                    last[k] = int(v) if v.isdigit() else v
                break
        out["capture_running"] = age < 60
    else:
        out["capture_running"] = False
    out["latest"] = last
    out["peers"] = last.get("nodes") if last else None
    out["pkts"] = last.get("pkts") if last else None
    # pkts counts ANY datagram (including junk/probes); real gossip needs a verified record, a pong or a pull response
    out["inbound_gossip"] = bool(last and (last.get("records", 0) > 0 or last.get("pongs", 0) > 0 or last.get("pullresp", 0) > 0))
    return out


class H(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    def log_message(self, *a):
        pass
    def _send(self, code, obj):
        b = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header("content-type", "application/json")
        self.send_header("content-length", str(len(b)))
        self.send_header("access-control-allow-origin", "*")
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(b)
    def do_HEAD(self):
        self.do_GET()
    def do_GET(self):
        p = self.path.split("?")[0]
        try:
            if p == "/healthz":
                s = snapshot()
                return self._send(200, {"ok": True, "capture_running": s["capture_running"], "pkts": s["pkts"], "advertise_ip": s.get("advertise_ip")})
            if p in ("/status", "/status.json", "/"):
                return self._send(200, snapshot())
        except Exception as e:
            return self._send(500, {"error": type(e).__name__})
        self._send(404, {"error": "not found"})


class Srv(ThreadingHTTPServer):
    address_family = socket.AF_INET6
    daemon_threads = True
    def server_bind(self):
        self.socket.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 0)
        super().server_bind()


if __name__ == "__main__":
    Srv(("::", PORT), H).serve_forever()
