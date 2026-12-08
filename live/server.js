// clawd-live: realtime aggregator for the Lean Solana client / Clawd Compute Fly stack.
// Zero dependencies (Node >= 20). Polls the other Fly apps over the private 6PN network
// (*.internal) and pushes snapshots to browsers over Server-Sent Events.
// Never holds or forwards LEAN_MCP_TOKEN: only public Lean MCP tool modes are proxied.
"use strict";
const http = require("http");
const fs = require("fs");
const path = require("path");
const dns = require("dns").promises;

const PORT = +(process.env.PORT || 8080);
const LEAN_MCP_URL = process.env.LEAN_MCP_URL || "https://musebook-lean-poc.fly.dev/mcp";
const PORTAL_URL = process.env.PORTAL_URL || "https://mcp.clawdcompute.us/mcp";
const PUBLIC_RPC = process.env.PUBLIC_RPC || "https://api.mainnet-beta.solana.com";
const VALIDATOR_STATUS = process.env.VALIDATOR_STATUS || "http://musebook-validator.internal:8080/status.json";
const VALIDATOR_HEALTH = process.env.VALIDATOR_HEALTH || "http://musebook-validator.internal:8080/healthz";
const GOSSIP_STATUS = process.env.GOSSIP_STATUS || "http://musebook-gossip.internal:8080/status.json";
const PROOFS_STATUS = process.env.PROOFS_STATUS || "http://solanaos-lean-proofs.internal:8080/status.json";
const PROOFS_HEALTH = process.env.PROOFS_HEALTH || "http://solanaos-lean-proofs.internal:8080/healthz";
const PROVER_APP = "musebook-prover";
const APPS = ["musebook-validator", "musebook-gossip", "musebook-lean-poc", "musebook-prover", "solanaos-lean-proofs", "clawd-three-worlds-ui", "clawd-live"];
const PUBLIC_DIR = path.join(__dirname, "public");
const STARTED = Date.now();

// ---------------------------------------------------------------- state
const state = {
  service: "clawd-live",
  started_utc: new Date(STARTED).toISOString(),
  fly: { app: process.env.FLY_APP_NAME || null, region: process.env.FLY_REGION || null, machine: process.env.FLY_MACHINE_ID || null },
  validator: { ok: false, note: "not polled yet" },
  gossip: { ok: false, note: "not polled yet" },
  mainnet: { ok: false, note: "not polled yet" },
  apps: { ok: false, note: "not polled yet" },
  prover: { ok: false, note: "not polled yet" },
  proofs: { ok: false, note: "not polled yet" },
  lean: { ok: false, note: "not polled yet" },
  portal: { ok: false, note: "not polled yet" },
  tools: {},          // last result per Lean tool (shared across viewers)
  history: { slot: [], gossip: [], public_slot: [] },
  activity: [],
};
const clients = new Set();
let seq = 0;

function now() { return new Date().toISOString(); }
function pushHist(key, v, max = 120) { const a = state.history[key]; a.push(v); if (a.length > max) a.shift(); }
function activity(kind, text) {
  state.activity.unshift({ t: now(), kind, text });
  if (state.activity.length > 60) state.activity.pop();
  broadcast("activity", state.activity[0]);
}
function broadcast(event, data) {
  const msg = `id: ${++seq}\nevent: ${event}\ndata: ${JSON.stringify(data)}\n\n`;
  for (const res of clients) { try { res.write(msg); } catch (_) {} }
}
function publish(section) { broadcast("section", { section, data: state[section], history: state.history }); }

async function fetchJson(url, opts = {}, timeoutMs = 6000) {
  const ctl = new AbortController();
  const t = setTimeout(() => ctl.abort(), timeoutMs);
  const t0 = Date.now();
  try {
    const r = await fetch(url, { ...opts, signal: ctl.signal });
    const text = await r.text();
    let body; try { body = JSON.parse(text); } catch { body = text; }
    return { status: r.status, ms: Date.now() - t0, body };
  } finally { clearTimeout(t); }
}
async function resolve6(host) { try { return await dns.resolve6(host); } catch { return []; } }

// ---------------------------------------------------------------- pollers
async function pollValidator() {
  try {
    const [s, h] = await Promise.allSettled([fetchJson(VALIDATOR_STATUS), fetchJson(VALIDATOR_HEALTH, {}, 4000)]);
    if (s.status !== "fulfilled" || s.value.status !== 200 || typeof s.value.body !== "object") throw new Error(s.reason ? String(s.reason.cause?.code || s.reason.message) : "HTTP " + s.value.status);
    const b = s.value.body;
    const slot = b.chain && /^\d+$/.test(String(b.chain.cluster_slot)) ? +b.chain.cluster_slot : null;
    state.validator = { ok: true, source: VALIDATOR_STATUS.replace(/^http:\/\//, ""), latency_ms: s.value.ms, polled_utc: now(),
      healthz: h.status === "fulfilled" ? { status: h.value.status, body: h.value.body } : { error: "unreachable" }, status: b };
    if (slot) pushHist("slot", { t: Date.now(), v: slot });
  } catch (e) {
    state.validator = { ok: false, polled_utc: now(), note: "unavailable: validator status sidecar not reachable over 6PN (" + e.message + ")" };
  }
  publish("validator");
}
async function pollGossip() {
  try {
    const r = await fetchJson(GOSSIP_STATUS);
    if (r.status !== 200 || typeof r.body !== "object") throw new Error("HTTP " + r.status);
    state.gossip = { ok: true, source: GOSSIP_STATUS.replace(/^http:\/\//, ""), latency_ms: r.ms, polled_utc: now(), status: r.body };
    const l = r.body.latest || {};
    pushHist("gossip", { t: Date.now(), pkts: l.pkts ?? r.body.pkts ?? 0, pulls: l.pulls ?? 0, pullresp: l.pullresp ?? 0, pongs: l.pongs ?? 0, peers: r.body.peers ?? 0 });
  } catch (e) {
    state.gossip = { ok: false, polled_utc: now(), note: "unavailable: gossip status sidecar not reachable over 6PN (" + (e.cause?.code || e.message) + ")" };
  }
  publish("gossip");
}
async function pollMainnet() {
  try {
    const body = JSON.stringify([{ jsonrpc: "2.0", id: 1, method: "getSlot", params: [{ commitment: "confirmed" }] }, { jsonrpc: "2.0", id: 2, method: "getEpochInfo" }]);
    const r = await fetchJson(PUBLIC_RPC, { method: "POST", headers: { "content-type": "application/json" }, body });
    if (r.status !== 200 || !Array.isArray(r.body)) throw new Error("HTTP " + r.status);
    const byId = Object.fromEntries(r.body.map((x) => [x.id, x.result])); const slot = byId[1], ep = byId[2];
    if (typeof slot !== "number") throw new Error("bad getSlot reply");
    state.mainnet = { ok: true, source: PUBLIC_RPC + " (public reference RPC, no key)", latency_ms: r.ms, polled_utc: now(), slot, epoch: ep && ep.epoch, slot_index: ep && ep.slotIndex, slots_in_epoch: ep && ep.slotsInEpoch };
    pushHist("public_slot", { t: Date.now(), v: slot });
  } catch (e) {
    state.mainnet = { ok: false, polled_utc: now(), note: "unavailable: public mainnet RPC did not answer (" + (e.cause?.code || e.message) + ")" };
  }
  publish("mainnet");
}
async function pollApps() {
  const out = {};
  await Promise.all(APPS.map(async (a) => {
    const addrs = await resolve6(a + ".internal");
    out[a] = { private_dns: a + ".internal", running_machines: addrs.length, aaaa: addrs.slice(0, 3) };
  }));
  state.apps = { ok: true, polled_utc: now(), meaning: "Fly .internal DNS lists only machines that are running right now; resolving never wakes a stopped machine", apps: out };
  publish("apps");
}
// Prover: never wake it. Only talk to it directly over 6PN when .internal already resolves
// (direct 6PN traffic bypasses fly-proxy, so it neither starts nor keeps alive the machine).
async function pollProver() {
  const addrs = await resolve6(PROVER_APP + ".internal");
  if (!addrs.length) {
    state.prover = { ok: true, running: false, polled_utc: now(), note: "stopped (auto-stop). Not woken: clawd-live only checks it when it is already running." };
  } else {
    try {
      const r = await fetchJson(`http://[${addrs[0]}]:8080/healthz`, {}, 4000);
      state.prover = { ok: true, running: true, polled_utc: now(), healthz: { status: r.status, body: r.body, latency_ms: r.ms }, note: "running; /healthz checked directly over 6PN (does not keep it awake). Proving endpoints are token-protected and not exposed here." };
    } catch (e) {
      const code = e.cause?.code || e.message;
      state.prover = { ok: true, running: true, health_verified: false, polled_utc: now(), healthz: null,
        note: code === "ECONNREFUSED"
          ? "running (its machine is on 6PN), but /healthz refuses 6PN connections: the prover API listens on IPv4 only. Health is not independently verified here, and clawd-live will not go through the public URL because that would keep it awake."
          : "running (its machine is on 6PN), but /healthz did not answer over 6PN (" + code + "); it may still be loading its model" };
    }
  }
  publish("prover");
}

// Proofs service: no documented status endpoint. Presence comes from .internal DNS
// (running machines only); /status.json and /healthz are probed over 6PN and whatever
// does not answer is reported as not exposed, never guessed.
async function pollProofs() {
  const addrs = await resolve6("solanaos-lean-proofs.internal");
  if (!addrs.length) {
    state.proofs = { ok: true, running: false, running_machines: 0, polled_utc: now(), note: "not running: solanaos-lean-proofs does not resolve on .internal right now (Fly only lists running machines). Nothing here wakes it." };
  } else {
    const [s, h] = await Promise.allSettled([fetchJson(PROOFS_STATUS, {}, 4000), fetchJson(PROOFS_HEALTH, {}, 4000)]);
    const st = s.status === "fulfilled" && s.value.status === 200 && typeof s.value.body === "object" ? s.value.body : null;
    const hz = h.status === "fulfilled" ? { status: h.value.status, body: h.value.body } : { error: "unreachable" };
    state.proofs = { ok: true, running: true, running_machines: addrs.length, polled_utc: now(), status: st, healthz: hz,
      note: st ? "status read from the app's /status.json over 6PN" : "running (its machine is on 6PN), but no /status.json answered over 6PN: the app documents no status endpoint, so only /healthz was probed" };
  }
  publish("proofs");
}

// ---------------------------------------------------------------- MCP
async function mcp(url, method, params, timeoutMs = 120000) {
  const r = await fetchJson(url, { method: "POST", headers: { "content-type": "application/json", accept: "application/json, text/event-stream", "user-agent": "clawd-live/1.0" },
    body: JSON.stringify({ jsonrpc: "2.0", id: Date.now(), method, params: params || {} }) }, timeoutMs);
  let body = r.body;
  if (typeof body === "string" && body.includes("data:")) { const line = body.split("\n").find((l) => l.startsWith("data:")); body = JSON.parse(line.slice(5)); }
  if (r.status !== 200 || !body || body.error) throw new Error(body && body.error ? body.error.message : "HTTP " + r.status);
  return { ms: r.ms, result: body.result };
}
async function leanTool(name, args, timeoutMs) {
  const { ms, result } = await mcp(LEAN_MCP_URL, "tools/call", { name, arguments: args }, timeoutMs);
  const text = result.content && result.content[0] ? result.content[0].text : "";
  let data; try { data = JSON.parse(text); } catch { data = text; }
  return { ms, isError: !!result.isError, data };
}
async function pollLean() {
  try {
    const r = await leanTool("lean_client_status", {}, 30000);
    if (r.isError) throw new Error(typeof r.data === "string" ? r.data.slice(0, 200) : "tool error");
    const d = r.data; if (d && d.peers) for (const p of Object.values(d.peers)) if (p.status_endpoint && p.status_endpoint.body) p.status_endpoint.body = "(see the dedicated panel)";
    state.lean = { ok: true, source: LEAN_MCP_URL, latency_ms: r.ms, polled_utc: now(), status: d };
  } catch (e) {
    state.lean = { ok: false, polled_utc: now(), note: "unavailable: Lean MCP lean_client_status failed (" + (e.cause?.code || e.message) + ")" };
  }
  publish("lean");
}
async function pollPortal() {
  try {
    const { ms, result } = await mcp(PORTAL_URL, "tools/list", {}, 20000);
    const tools = result.tools || [];
    const prefixes = {};
    for (const t of tools) { const p = t.name.includes("_") ? t.name.split("_")[0] : t.name; prefixes[p] = (prefixes[p] || 0) + 1; }
    state.portal = { ok: true, source: PORTAL_URL, latency_ms: ms, polled_utc: now(), tool_count: tools.length,
      lean_tools: tools.filter((t) => t.name.startsWith("lean_")).map((t) => ({ name: t.name, description: (t.description || "").slice(0, 220) })),
      top_prefixes: Object.entries(prefixes).sort((a, b) => b[1] - a[1]).slice(0, 14) };
  } catch (e) {
    state.portal = { ok: false, polled_utc: now(), note: "unavailable: portal tools/list failed (" + (e.cause?.code || e.message) + ")" };
  }
  publish("portal");
}

// ---------------------------------------------------------------- tool proxy (public modes only)
const SBPF_HEX = /^([0-9a-f]{16}){1,512}$/;
function sanitize(name, a) {
  a = a && typeof a === "object" ? a : {};
  const int = (v, lo, hi, d) => { v = parseInt(v, 10); return Number.isFinite(v) ? Math.min(hi, Math.max(lo, v)) : d; };
  const str = (v, max) => (typeof v === "string" ? v.trim().slice(0, max) : undefined);
  switch (name) {
    case "lean_list_theorems": { const o = { limit: int(a.limit, 1, 1000, 1000) }; const m = str(a.module, 80), q = str(a.query, 80); if (m) o.module = m; if (q) o.query = q; return o; }
    case "lean_verify_proof": { // public shipped-module mode only; arbitrary {source} needs the bearer token and is never proxied
      const m = str(a.module, 80); if (!m || !/^[A-Za-z0-9_.]+$/.test(m)) throw new Error("module is required (e.g. Poc.Amm). Arbitrary-source checking needs the owner's bearer token and is not exposed here.");
      const o = { module: m }; const t = str(a.theorem, 160); if (t) { if (!/^[A-Za-z0-9_.']+$/.test(t)) throw new Error("bad theorem name"); o.theorem = t; } return o; }
    case "lean_execute_sbpf": { const h = (str(a.program_hex, 8192) || "").toLowerCase().replace(/[\s_]/g, ""); if (!SBPF_HEX.test(h)) throw new Error("program_hex must be whole 8-byte instructions in hex"); return { program_hex: h }; }
    case "lean_compare_agave": { const o = { cases_per_family: int(a.cases_per_family, 1, 500, 50) }; if (a.seed !== undefined && a.seed !== "") o.seed = int(a.seed, 0, 2 ** 31 - 1, 1); const h = (str(a.program_hex, 8192) || "").toLowerCase().replace(/\s/g, ""); if (h) { if (!SBPF_HEX.test(h)) throw new Error("bad program_hex"); o.program_hex = h; } return o; }
    case "lean_vote_proof": return { suite: ["all", "vote", "tower", "init", "switch"].includes(a.suite) ? a.suite : "all" };
    case "lean_benchmarks": return { suite: "crypto" };
    case "lean_client_status": return {};
    default: throw new Error("tool not allowed");
  }
}
const HEAVY = new Set(["lean_verify_proof", "lean_benchmarks", "lean_compare_agave"]);
const cache = new Map(); // key -> {t, value}
const inflight = new Map();
let heavyBusy = 0;
const buckets = new Map();
function rateOk(ip) { const n = Date.now(); const b = buckets.get(ip) || { tokens: 10, t: n }; b.tokens = Math.min(10, b.tokens + (n - b.t) / 6000); b.t = n; if (b.tokens < 1) { buckets.set(ip, b); return false; } b.tokens -= 1; buckets.set(ip, b); return true; }
async function runTool(name, args, origin) {
  const key = name + JSON.stringify(args);
  const ttl = name === "lean_benchmarks" ? 120000 : name === "lean_execute_sbpf" ? 600000 : 300000;
  const c = cache.get(key); if (c && Date.now() - c.t < ttl) return { ...c.value, cached: true };
  if (inflight.has(key)) return inflight.get(key);
  if (HEAVY.has(name) && heavyBusy >= 1) throw Object.assign(new Error("another heavy Lean job is running; try again in a few seconds"), { code: 429 });
  const p = (async () => {
    if (HEAVY.has(name)) heavyBusy++;
    try {
      const r = await leanTool(name, args, 150000);
      const value = { tool: name, args, ran_utc: now(), ms: r.ms, isError: r.isError, data: r.data };
      cache.set(key, { t: Date.now(), value });
      if (cache.size > 300) cache.delete(cache.keys().next().value);
      state.tools[name] = value; broadcast("tool", value);
      activity("tool", `${name}${Object.keys(args).length ? " " + JSON.stringify(args).slice(0, 80) : ""} → ${r.isError ? "error" : "ok"} in ${(r.ms / 1000).toFixed(1)}s (${origin})`);
      return value;
    } finally { if (HEAVY.has(name)) heavyBusy--; inflight.delete(key); }
  })();
  inflight.set(key, p); return p;
}

// ---------------------------------------------------------------- scheduling
function every(ms, fn, cond) { const tick = async () => { if (!cond || cond()) { try { await fn(); } catch (e) { console.error(fn.name, e.message); } } }; tick(); return setInterval(tick, ms); }
const viewers = () => clients.size > 0;
every(3000, pollValidator);
every(3000, pollGossip);
every(5000, pollMainnet);
every(15000, pollApps);
every(15000, pollProofs);
every(60000, pollProver);
// Lean MCP and portal sit behind auto-stopping apps: poll them only while someone is watching.
let lastLean = 0;
setInterval(() => { if (viewers() && Date.now() - lastLean > 20000) { lastLean = Date.now(); pollLean(); } }, 2000);
every(300000, pollPortal);
async function warm(origin) {
  for (const [n, a] of [["lean_list_theorems", { limit: 1000 }], ["lean_vote_proof", { suite: "all" }], ["lean_compare_agave", { cases_per_family: 50 }], ["lean_benchmarks", { suite: "crypto" }]]) {
    try { await runTool(n, a, origin); } catch (e) { state.tools[n] = { tool: n, args: a, ran_utc: now(), isError: true, data: "unavailable: " + e.message }; broadcast("tool", state.tools[n]); }
  }
}
setTimeout(() => warm("startup warm-up"), 2000);
setInterval(() => { if (viewers()) warm("15-min refresh"); }, 15 * 60000);

// ---------------------------------------------------------------- http
const MIME = { ".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".css": "text/css; charset=utf-8", ".svg": "image/svg+xml", ".png": "image/png", ".ico": "image/x-icon", ".json": "application/json", ".webp": "image/webp" };
const SEC = { "x-content-type-options": "nosniff", "referrer-policy": "no-referrer", "x-frame-options": "DENY",
  "content-security-policy": "default-src 'self'; img-src 'self' data:; style-src 'self' 'unsafe-inline'; script-src 'self'; connect-src 'self'; base-uri 'none'; frame-ancestors 'none'" };
function send(res, code, body, type = "application/json") { res.writeHead(code, { "content-type": type, "cache-control": "no-store", ...SEC }); res.end(typeof body === "string" || Buffer.isBuffer(body) ? body : JSON.stringify(body)); }
function clientIp(req) { return String(req.headers["fly-client-ip"] || req.socket.remoteAddress || "?"); }

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, "http://x");
  try {
    if (url.pathname === "/healthz") return send(res, 200, { ok: true, uptime_s: Math.round((Date.now() - STARTED) / 1000), viewers: clients.size });
    if (url.pathname === "/api/state") return send(res, 200, { ...state, viewers: clients.size, now_utc: now() });
    if (url.pathname === "/api/events") {
      res.writeHead(200, { "content-type": "text/event-stream", "cache-control": "no-store", connection: "keep-alive", "x-accel-buffering": "no" });
      res.write(`retry: 3000\nevent: hello\ndata: ${JSON.stringify({ ...state, viewers: clients.size + 1, now_utc: now() })}\n\n`);
      clients.add(res);
      broadcast("viewers", { viewers: clients.size });
      if (Date.now() - lastLean > 20000) { lastLean = Date.now(); pollLean(); }
      const ka = setInterval(() => { try { res.write(`event: ping\ndata: {"t":"${now()}","viewers":${clients.size}}\n\n`); } catch (_) {} }, 15000);
      req.on("close", () => { clearInterval(ka); clients.delete(res); broadcast("viewers", { viewers: clients.size }); });
      return;
    }
    if (url.pathname === "/api/tool" && req.method === "POST") {
      if (!rateOk(clientIp(req))) return send(res, 429, { error: "rate limited: ~10 calls/min per visitor" });
      let raw = ""; for await (const ch of req) { raw += ch; if (raw.length > 20000) return send(res, 413, { error: "too large" }); }
      let j; try { j = JSON.parse(raw || "{}"); } catch { return send(res, 400, { error: "bad json" }); }
      let args; try { args = sanitize(j.name, j.arguments); } catch (e) { return send(res, 400, { error: e.message }); }
      try { return send(res, 200, await runTool(j.name, args, "visitor")); }
      catch (e) { return send(res, e.code === 429 ? 429 : 502, { error: "unavailable: " + (e.cause?.code || e.message) }); }
    }
    if (req.method !== "GET" && req.method !== "HEAD") return send(res, 405, { error: "method not allowed" });
    let p = decodeURIComponent(url.pathname); if (p === "/") p = "/index.html";
    const f = path.normalize(path.join(PUBLIC_DIR, p));
    if (!f.startsWith(PUBLIC_DIR)) return send(res, 403, { error: "forbidden" });
    fs.readFile(f, (err, buf) => {
      if (err) return send(res, 404, "not found", "text/plain");
      res.writeHead(200, { "content-type": MIME[path.extname(f)] || "application/octet-stream", "cache-control": p === "/index.html" ? "no-cache" : "public, max-age=300", ...SEC });
      res.end(req.method === "HEAD" ? undefined : buf);
    });
  } catch (e) { console.error(e); send(res, 500, { error: "internal" }); }
});
server.listen(PORT, "::", () => console.log(`clawd-live listening on [::]:${PORT}`));
