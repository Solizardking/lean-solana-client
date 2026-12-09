#!/usr/bin/env python3
"""clawd-lean-web — additive rebuild (v6).

Serves the captured v5 static landing site byte-identically at its original
paths (/, /index.html, /app.css, /app.js, /favicon.svg, /lobster.svg),
replicates v5's /healthz payload shape and its plain "not found" 404s, and
adds the HABIT//CHECK module (check.py, from the lean demo) at /check*:

    GET  /check               cyberpunk upload page
    POST /check/api/upload    multipart CSV -> {id}
    GET  /check/api/stream    ?id= -> SSE verdict stream
    GET  /check/api/report    ?id= -> full report JSON
    POST /mcp                 Streamable HTTP MCP server ("clawd-lean"):
                              read-only Lean explorer tools backed by the
                              aggregator at aggregate.clawdcompute.us,
                              plus pq_registry_lookup (PQ key registry
                              read path, see pq_registry.py)
    GET  /mcp                 405 {"error":"method not allowed"}
    GET  /pq/registry         ?wallet=<addr>&cluster=mainnet|devnet ->
                              the wallet's PQ key registry record as JSON
                              ({"registered": false, ...} when it has none)

Stdlib only. The v5 response-header set (content types, cache-control,
security headers) is replicated on the legacy routes so the swap is
invisible to visitors; /check routes use check.py's own send semantics.
"""
import json, os, time, urllib.error, urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

START = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
STATIC_DIR = os.path.join(HERE, "static")

CSP = ("default-src 'self'; img-src 'self' data:; style-src 'self' "
       "'unsafe-inline'; script-src 'self'; connect-src 'self'; "
       "base-uri 'none'; frame-ancestors 'none'")

# path -> (file, content-type, cache-control) — captured from live v5.
STATIC_SPEC = {
    "/":            ("index.html",  "text/html; charset=utf-8",       "no-cache"),
    "/index.html":  ("index.html",  "text/html; charset=utf-8",       "no-cache"),
    "/app.css":     ("app.css",     "text/css; charset=utf-8",        "public, max-age=300"),
    "/app.js":      ("app.js",      "text/javascript; charset=utf-8", "public, max-age=300"),
    "/favicon.svg": ("favicon.svg", "image/svg+xml",                  "public, max-age=300"),
    "/lobster.svg": ("lobster.svg", "image/svg+xml",                  "public, max-age=300"),
}
STATIC = {}
for _path, (_fn, _ct, _cc) in STATIC_SPEC.items():
    with open(os.path.join(STATIC_DIR, _fn), "rb") as _f:
        STATIC[_path] = (_f.read(), _ct, _cc)

try:
    import check as habit_check  # noqa: E402  (HABIT//CHECK — additive /check routes)
except Exception:  # pragma: no cover — a check-module failure must never break the site
    habit_check = None

try:
    import pq_registry  # noqa: E402  (PQ key registry read path — /pq/registry + MCP tool)
except Exception:  # pragma: no cover — registry failure must never break the site
    pq_registry = None


# ── MCP server (/mcp) ────────────────────────────────────────────────────────
# Streamable HTTP, read-only, no auth (same posture as decide.clawdcompute.us
# for public read data). Every tool is a thin pass-through to the Lean
# explorer aggregator; upstream failures surface as MCP tool errors carrying
# the real status — data is never fabricated.
AGGREGATOR = "https://aggregate.clawdcompute.us"
MCP_PROTOCOL = "2025-03-26"
MCP_SERVER_INFO = {"name": "clawd-lean", "version": "0.1.0"}
_AGG_UA = "Mozilla/5.0 (compatible; clawd-lean-mcp/0.1.0)"


class UpstreamError(Exception):
    def __init__(self, detail):
        super().__init__(detail)
        self.detail = detail


def _agg_get(api_path):
    """GET an aggregator API path; retry once, then raise UpstreamError."""
    last = None
    for _attempt in range(2):
        try:
            req = urllib.request.Request(
                AGGREGATOR + api_path,
                headers={"User-Agent": _AGG_UA, "Accept": "application/json"})
            with urllib.request.urlopen(req, timeout=20) as resp:
                raw = resp.read().decode("utf-8", "replace")
            try:
                return json.loads(raw)
            except ValueError:
                return {"raw": raw}
        except urllib.error.HTTPError as e:
            last = f"aggregator GET {api_path} -> HTTP {e.code}"
            try:
                body = e.read().decode("utf-8", "replace")[:300]
                if body:
                    last += f": {body}"
            except Exception:
                pass
        except Exception as e:  # DNS / connect / timeout / TLS
            last = f"aggregator GET {api_path} failed: {type(e).__name__}: {e}"
    raise UpstreamError(last or f"aggregator GET {api_path} failed")


def _tool_lean_stats(_args):
    return _agg_get("/api/stats")


def _tool_lean_projects(_args):
    return _agg_get("/api/projects")


def _tool_lean_ledger(_args):
    # The aggregator's /api/ledger takes no limit/project parameters (they
    # are ignored upstream), so the tool returns the API's own full shape.
    return _agg_get("/api/ledger")


def _tool_lean_live(_args):
    return _agg_get("/api/live")


def _tool_pq_registry_lookup(args):
    if pq_registry is None:
        raise UpstreamError("pq registry module unavailable")
    try:
        return pq_registry.lookup(args.get("wallet") or "",
                                  args.get("cluster") or "mainnet")
    except pq_registry.RegistryError as e:
        raise UpstreamError(str(e))


def _tool_lean_health(_args):
    agg = _agg_get("/api/health")
    return {
        "aggregator": agg,
        "app": {
            "name": "clawd-lean-web",
            "ok": True,
            "uptime_s": int(time.time() - START),
            "mcp": {"server": MCP_SERVER_INFO, "protocol": MCP_PROTOCOL},
        },
    }


MCP_TOOLS = [
    {
        "name": "lean_stats",
        "description": "Aggregate Lean proof-explorer statistics from "
                       "aggregate.clawdcompute.us: total proof-ledger records, "
                       "proved vs sorry-open counts for our projects, the named "
                       "open sorries, and third-party claim records.",
        "inputSchema": {"type": "object", "properties": {},
                        "additionalProperties": False},
        "handler": _tool_lean_stats,
    },
    {
        "name": "lean_projects",
        "description": "The Lean explorer project list: each tracked Lean/"
                       "Solana project with repo, theorem counts, proved and "
                       "sorry-open counts.",
        "inputSchema": {"type": "object", "properties": {},
                        "additionalProperties": False},
        "handler": _tool_lean_projects,
    },
    {
        "name": "lean_ledger",
        "description": "The full Lean proof ledger from the aggregator "
                       "(stats, projects and every proof record with status). "
                       "The upstream API takes no filter parameters, so the "
                       "complete payload is returned.",
        "inputSchema": {"type": "object", "properties": {},
                        "additionalProperties": False},
        "handler": _tool_lean_ledger,
    },
    {
        "name": "lean_live",
        "description": "Live Lean Client node panel (via the aggregator): "
                       "mainnet identity, tip/replay slots, signatures and "
                       "blocks verified, votes cast, uptime.",
        "inputSchema": {"type": "object", "properties": {},
                        "additionalProperties": False},
        "handler": _tool_lean_live,
    },
    {
        "name": "pq_registry_lookup",
        "description": "Look up a Solana wallet's record in the Clawd PQ "
                       "key registry: derives the record PDA "
                       "([\"pq-key-registry\", authority]) for the "
                       "registry program, fetches and decodes the "
                       "120-byte record, and returns the registered "
                       "schemes (fn-dsa-512 is Falcon-512) and the "
                       "SHA-256 Merkle commitment over the wallet's PQ "
                       "public keys (the keys themselves are not stored "
                       "on chain; they are proven against the commitment "
                       "off chain). Returns registered=false when the "
                       "wallet has no record. cluster defaults to "
                       "mainnet; devnet selects the devnet program.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "wallet": {"type": "string",
                           "description": "Base58 Ed25519 wallet address."},
                "cluster": {"type": "string", "enum": ["mainnet", "devnet"],
                            "description": "Cluster to read (default mainnet)."},
            },
            "required": ["wallet"],
            "additionalProperties": False,
        },
        "handler": _tool_pq_registry_lookup,
    },
    {
        "name": "lean_health",
        "description": "Health of the Lean explorer aggregator (its sources "
                       "and record counts) plus this app's own status.",
        "inputSchema": {"type": "object", "properties": {},
                        "additionalProperties": False},
        "handler": _tool_lean_health,
    },
]
_MCP_BY_NAME = {t["name"]: t for t in MCP_TOOLS}


def _mcp_result(req_id, result):
    return {"jsonrpc": "2.0", "id": req_id, "result": result}


def _mcp_error(req_id, code, message):
    return {"jsonrpc": "2.0", "id": req_id,
            "error": {"code": code, "message": message}}


def _mcp_dispatch(req):
    """One JSON-RPC request -> response dict, or None for notifications."""
    method = req.get("method")
    req_id = req.get("id")
    params = req.get("params") or {}
    if method == "initialize":
        return _mcp_result(req_id, {
            "protocolVersion": MCP_PROTOCOL,
            "capabilities": {"tools": {}},
            "serverInfo": MCP_SERVER_INFO,
        })
    if method == "ping":
        return _mcp_result(req_id, {})
    if method == "tools/list":
        tools = [{k: t[k] for k in ("name", "description", "inputSchema")}
                 for t in MCP_TOOLS]
        return _mcp_result(req_id, {"tools": tools})
    if method == "tools/call":
        name = params.get("name")
        tool = _MCP_BY_NAME.get(name)
        if tool is None:
            return _mcp_error(req_id, -32602, f"unknown tool: {name}")
        args = params.get("arguments") or {}
        try:
            data = tool["handler"](args)
        except UpstreamError as e:
            return _mcp_result(req_id, {
                "content": [{"type": "text", "text": f"upstream error: {e.detail}"}],
                "isError": True,
            })
        return _mcp_result(req_id, {
            "content": [{"type": "text",
                         "text": json.dumps(data, separators=(",", ":"))}],
            "structuredContent": data,
        })
    if req_id is None:
        return None  # unknown notification — accept silently
    return _mcp_error(req_id, -32601, f"method not found: {method}")


class H(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    # ── v5-faithful send (legacy routes) ────────────────────────────────────
    def _security_headers(self):
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Content-Security-Policy", CSP)

    def _send_v5(self, code, body, ctype, cache_control, head_only=False):
        if isinstance(body, str):
            body = body.encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Cache-Control", cache_control)
        self._security_headers()
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        if not head_only:
            self.wfile.write(body)

    def _not_found(self, head_only=False):
        self._send_v5(404, b"not found", "text/plain", "no-store", head_only)

    # ── check.py send (mirrors demo/server.py's _send exactly) ──────────────
    def _send(self, code, body, ctype="application/json"):
        if isinstance(body, str):
            body = body.encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    # ── MCP (/mcp) ──────────────────────────────────────────────────────────
    def _handle_mcp_post(self):
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            length = 0
        raw = self.rfile.read(length) if length > 0 else b""
        try:
            req = json.loads(raw.decode("utf-8"))
        except Exception:
            self._send(400, json.dumps(_mcp_error(None, -32700, "parse error")))
            return
        if isinstance(req, list):  # JSON-RPC batch
            responses = [r for r in (_mcp_dispatch(item) for item in req
                                     if isinstance(item, dict)) if r is not None]
            if not responses:
                self.send_response(202)
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            self._send(200, json.dumps(responses))
            return
        if not isinstance(req, dict):
            self._send(400, json.dumps(_mcp_error(None, -32600, "invalid request")))
            return
        resp = _mcp_dispatch(req)
        if resp is None:  # notification — accepted, no body (Streamable HTTP)
            self.send_response(202)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        self._send(200, json.dumps(resp))

    # ── routing ─────────────────────────────────────────────────────────────
    def do_GET(self):
        path = self.path.split("?")[0]
        if path == "/mcp":
            self._send_v5(405, json.dumps({"error": "method not allowed"},
                                          separators=(",", ":")),
                          "application/json", "no-store")
            return
        hit = STATIC.get(path)
        if hit is not None:
            body, ct, cc = hit
            self._send_v5(200, body, ct, cc)
            return
        if path == "/healthz":
            payload = json.dumps(
                {"ok": True, "uptime_s": int(time.time() - START), "viewers": 0},
                separators=(",", ":"))
            self._send_v5(200, payload, "application/json", "no-store")
            return
        if path == "/pq/registry":
            self._handle_pq_registry()
            return
        if habit_check is not None and self.path.startswith("/check"):
            if habit_check.handle_get(self):
                return
        self._not_found()

    def _handle_pq_registry(self):
        if pq_registry is None:
            self._send(503, json.dumps({"error": "pq registry unavailable"}))
            return
        from urllib.parse import parse_qs, urlparse
        q = parse_qs(urlparse(self.path).query)
        wallet = (q.get("wallet") or [""])[0]
        cluster = (q.get("cluster") or ["mainnet"])[0]
        if not wallet:
            self._send(400, json.dumps(
                {"error": "wallet query parameter is required"}))
            return
        try:
            data = pq_registry.lookup(wallet, cluster)
        except pq_registry.RegistryError as e:
            self._send(400, json.dumps({"error": str(e)}))
            return
        self._send(200, json.dumps(data))

    def do_HEAD(self):
        path = self.path.split("?")[0]
        hit = STATIC.get(path)
        if hit is not None:
            body, ct, cc = hit
            self._send_v5(200, body, ct, cc, head_only=True)
            return
        self._not_found(head_only=True)

    def do_POST(self):
        if self.path.split("?")[0] == "/mcp":
            self._handle_mcp_post()
            return
        if habit_check is not None and self.path.startswith("/check"):
            if habit_check.handle_post(self):
                return
        self._not_found()


if __name__ == "__main__":
    port = int(os.environ.get("PORT", "8080"))
    srv = ThreadingHTTPServer(("0.0.0.0", port), H)
    print(f"clawd-lean-web replica + /check listening on :{port}", flush=True)
    srv.serve_forever()
