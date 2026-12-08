"use strict";
(() => {
const $ = (s, r = document) => r.querySelector(s);
const esc = (v) => String(v ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const fmt = (n) => (n == null || n === "" ? "–" : Number(n).toLocaleString("en-US"));
const ago = (iso) => { if (!iso) return "–"; const s = Math.max(0, (Date.now() - Date.parse(iso)) / 1000); return s < 60 ? s.toFixed(0) + "s ago" : s < 3600 ? (s / 60).toFixed(0) + "m ago" : (s / 3600).toFixed(1) + "h ago"; };
const kv = (rows) => `<table class="kv">${rows.filter(Boolean).map(([k, v]) => `<tr><td>${esc(k)}</td><td>${v}</td></tr>`).join("")}</table>`;
const pill = (el, cls, text) => { if (!el) return; el.className = "pill " + cls; el.textContent = text; };
const unavailable = (note) => `<div class="unavail">${esc(note || "unavailable")}</div>`;
let S = { history: { slot: [], gossip: [], public_slot: [] }, tools: {} };
let events = 0;

// ------------------------------------------------------------ SSE
function connect() {
  const es = new EventSource("/api/events");
  const conn = $("#conn");
  es.addEventListener("hello", (e) => { S = JSON.parse(e.data); conn.className = "conn live"; renderAll(); (S.activity || []).slice().reverse().forEach((a) => feed(a, true)); });
  es.addEventListener("section", (e) => { const m = JSON.parse(e.data); S[m.section] = m.data; S.history = m.history; tick(m.section); render(m.section); });
  es.addEventListener("tool", (e) => { const t = JSON.parse(e.data); S.tools[t.tool] = t; renderTool(t.tool); tick(t.tool); });
  es.addEventListener("activity", (e) => feed(JSON.parse(e.data)));
  es.addEventListener("viewers", (e) => setViewers(JSON.parse(e.data).viewers));
  es.addEventListener("ping", (e) => { setViewers(JSON.parse(e.data).viewers); tick("ping"); });
  es.onopen = () => { conn.className = "conn live"; };
  es.onerror = () => { conn.className = "conn down"; $("span", conn).textContent = "reconnecting…"; };
}
function tick(what) { events++; const c = $("#conn span"); c.textContent = `live · ${events} events`; $("#ticker").textContent = `${new Date().toLocaleTimeString()} · ${what} updated`; }
function setViewers(n) { $("#viewers").textContent = `${n} watching`; }
function feed(a, quiet) {
  const ul = $("#feed"); const li = document.createElement("li");
  li.innerHTML = `<b>${esc(new Date(a.t).toLocaleTimeString())}</b> ${esc(a.text)}`;
  ul.prepend(li); while (ul.children.length > 40) ul.lastChild.remove();
}

// ------------------------------------------------------------ render
function renderAll() { ["validator", "gossip", "mainnet", "apps", "prover", "proofs", "lean", "portal"].forEach(render); Object.keys(S.tools || {}).forEach(renderTool); setViewers(S.viewers || 1); }
function render(k) { const f = R[k]; if (f) f(S[k]); renderTopo(); heroStats(); }
function spark(points, key = "v", color = "#ff6a3d") {
  if (!points || points.length < 2) return `<svg class="spark"></svg>`;
  const vs = points.map((p) => p[key]); const lo = Math.min(...vs), hi = Math.max(...vs), span = hi - lo || 1;
  const d = vs.map((v, i) => `${(i / (vs.length - 1)) * 300},${44 - ((v - lo) / span) * 40}`).join(" L");
  return `<svg class="spark" viewBox="0 0 300 46" preserveAspectRatio="none"><path d="M${d}" fill="none" stroke="${color}" stroke-width="2"/></svg>`;
}
const R = {
  validator(v) {
    const el = $("#c-validator .body"), p = $('[data-k="validator"]');
    if (!v || !v.ok) { pill(p, "bad", "unavailable"); el.innerHTML = unavailable(v && v.note); return; }
    const s = v.status, c = s.chain || {};
    pill(p, s.vote_loop_running ? "ok" : "warn", `${s.mode || "?"} · ${s.vote_loop_running ? "loop running" : "loop stopped"}`);
    el.innerHTML = `<div class="big flash">${fmt(c.cluster_slot)}<small>cluster slot</small></div>${spark(S.history.slot)}` + kv([
      ["vote loop", s.vote_loop_running ? '<span class="ok-t">running</span>' : '<span class="bad-t">stopped</span>'],
      ["mode", esc(s.mode) + (s.mode === "dry-run" ? ' <span class="muted">(no transactions sent)</span>' : "")],
      ["RPC fallback", s.rpc_fallback_configured ? '<span class="ok-t">configured (primary → backup)</span>' : '<span class="warn-t">none</span>'],
      ["status exit", esc(s.status_exit)],
      ["identity", esc(c.identity)], ["identity balance", esc(c.identity_balance)],
      ["vote account", esc(c.vote_account)], ["vote account state", esc(c.vote_account_state)], ["local tower", esc(c.local_tower)],
      ["/healthz", v.healthz && v.healthz.status ? `HTTP ${esc(v.healthz.status)}` : '<span class="bad-t">unreachable</span>'],
      ["source", `${esc(v.source)} · ${v.latency_ms} ms`], ["sidecar uptime", fmt(s.sidecar_uptime_s) + " s"],
    ]);
  },
  gossip(g) {
    const el = $("#c-gossip .body"), p = $('[data-k="gossip"]');
    if (!g || !g.ok) { pill(p, "bad", "unavailable"); el.innerHTML = unavailable(g && g.note); return; }
    const s = g.status, l = s.latest || {}, cap = s.capture || {}, m = cap.milestones || {};
    pill(p, s.inbound_gossip ? "ok" : s.capture_running ? "warn" : "bad", s.inbound_gossip ? "receiving" : s.capture_running ? "capturing · 0 inbound" : "stopped");
    const ms = [["1_inbound_packet", "inbound"], ["2_gate_ping_answered", "ping"], ["3_pull_response", "pull resp"], ["4_record_verified_fresh", "verified"]];
    el.innerHTML = `<div class="grid g2" style="gap:8px"><div class="big flash">${fmt(l.pulls)}<small>pulls sent</small></div><div class="big flash">${fmt(s.pkts ?? l.pkts)}<small>pkts in</small></div></div>${spark(S.history.gossip, "pulls", "#7aa8ff")}
      <div class="ms">${ms.map(([k, n]) => `<div class="${m[k] ? "done" : ""}">${esc(n)}<br>${m[k] ? "✓" : "–"}</div>`).join("")}</div>` + kv([
      ["peers / nodes", `${fmt(s.peers)} / ${fmt(l.nodes)}`], ["pongs", fmt(l.pongs)], ["pull responses", fmt(l.pullresp)], ["records verified", `${fmt(l.verified)} (bad ${fmt(l.bad)}, malformed ${fmt(l.malformed)})`],
      ["cluster", `${esc(cap.cluster)} · shred ${esc(cap.shred_version)}`], ["entrypoint", esc(cap.entrypoint)], ["advertised", esc(cap.advertised)],
      ["egress (ip_echo)", esc(s.preflight && s.preflight.ip_echo && s.preflight.ip_echo.observed_public_ip)], ["source", `${esc(g.source)} · ${g.latency_ms} ms`],
    ]) + (cap.warnings || []).map((w) => `<div class="warnbox">⚠ ${esc(w)}</div>`).join("");
  },
  mainnet(m) {
    const el = $("#c-mainnet .body"), p = $('[data-k="mainnet"]');
    if (!m || !m.ok) { pill(p, "bad", "unavailable"); el.innerHTML = unavailable(m && m.note); return; }
    pill(p, "ok", `${m.latency_ms} ms`);
    const v = S.validator && S.validator.ok && S.validator.status.chain ? +S.validator.status.chain.cluster_slot : null;
    const pct = m.slots_in_epoch ? (100 * m.slot_index / m.slots_in_epoch) : 0;
    el.innerHTML = `<div class="big flash">${fmt(m.slot)}<small>confirmed slot</small></div>${spark(S.history.public_slot, "v", "#5ef2c2")}` + kv([
      ["epoch", `${fmt(m.epoch)} · ${pct.toFixed(1)}%`], ["slot in epoch", `${fmt(m.slot_index)} / ${fmt(m.slots_in_epoch)}`],
      ["validator view", v ? `${fmt(v)} (${m.slot - v >= 0 ? "−" : "+"}${fmt(Math.abs(m.slot - v))} slots vs reference)` : "unavailable"],
      ["source", esc(m.source)], ["polled", ago(m.polled_utc)],
    ]);
  },
  apps() {},
  prover(p0) {
    const el = $("#c-prover .body"), p = $('[data-k="prover"]');
    if (!p0 || !p0.ok) { pill(p, p0 && p0.running ? "warn" : "bad", p0 && p0.running ? "starting" : "unavailable"); el.innerHTML = unavailable(p0 && p0.note); return; }
    pill(p, p0.running ? (p0.health_verified === false ? "warn" : "ok") : "warn", p0.running ? (p0.health_verified === false ? "running · health n/a" : "running") : "stopped (auto-stop)");
    el.innerHTML = kv([
      ["state", p0.running ? '<span class="ok-t">running</span>' : '<span class="warn-t">stopped, not woken</span>'],
      ["/healthz (6PN)", p0.healthz ? `HTTP ${esc(p0.healthz.status)} · ${esc(p0.healthz.latency_ms)} ms` : '<span class="warn-t">not verified</span>'],
      ["model", "DeepSeek-Prover-V2-7B (16 GB machine)"], ["checked", ago(p0.polled_utc) + " · every 60 s, cached"],
    ]) + `<p class="muted small">${esc(p0.note)}</p>`;
  },
  proofs(pf) {
    const el = $("#c-proofs .body"), p = $('[data-k="proofs"]');
    if (!el) return;
    if (!pf || !pf.ok) { pill(p, "bad", "unavailable"); el.innerHTML = unavailable(pf && pf.note); return; }
    const apps = (S.apps && S.apps.apps) || {};
    const n = pf.running_machines != null ? pf.running_machines : (apps["solanaos-lean-proofs"] ? apps["solanaos-lean-proofs"].running_machines : null);
    pill(p, pf.running ? "ok" : "warn", pf.running ? "running" : "not running");
    el.innerHTML = kv([
      ["state", pf.running ? '<span class="ok-t">running</span>' : '<span class="warn-t">not running</span>'],
      ["machines (6PN)", n == null ? "?" : esc(n)],
      ["/status.json (6PN)", pf.status ? "HTTP 200" : '<span class="warn-t">not exposed</span>'],
      ["/healthz (6PN)", pf.healthz && pf.healthz.status ? `HTTP ${esc(pf.healthz.status)}` : '<span class="warn-t">unreachable</span>'],
      ["app", "solanaos-lean-proofs · solanaos-lean-proofs.internal"],
      ["checked", ago(pf.polled_utc) + " · every 15 s"],
    ]) + (pf.status ? `<pre class="code">${esc(JSON.stringify(pf.status, null, 1).slice(0, 600))}</pre>` : "") + `<p class="muted small">${esc(pf.note || "")}</p>`;
  },
  lean(l) {
    const el = $("#c-lean .body"), p = $('[data-k="lean"]');
    if (!l || !l.ok) { pill(p, "bad", "unavailable"); el.innerHTML = unavailable(l && l.note); return; }
    const s = l.status, ev = s.build_time_evidence || {};
    pill(p, s.ok ? "ok" : "warn", s.ok ? `ok · ${l.latency_ms} ms` : "degraded");
    el.innerHTML = kv([
      ["toolchain", esc((s.build && s.build.lean_toolchain) || s.toolchain)], ["build", `sos ${esc(s.build && s.build.sos_commit)} · lsc ${esc(s.build && s.build.lsc_commit)}`],
      ["machine", `${esc(s.machine && s.machine.fly_app)} · ${esc(s.machine && s.machine.region)}`], ["uptime", fmt(s.uptime_s) + " s"],
      ["CPU features", esc((s.lsc_cpu_features || []).join(" "))],
      ["sorry gate", esc((ev["sorry-gate.txt"] || [])[0] || "–")],
      ["vote tests (build)", esc((ev["vote-tests.txt"] || []).filter((x) => x.startsWith("PASS")).length + " PASS")],
      ["polled", ago(l.polled_utc) + " · while someone is watching"],
    ]);
  },
  portal(pt) {
    const pp = $("#pt-pill");
    if (!pt || !pt.ok) { pill(pp, "bad", "unavailable"); $("#pt-tools").innerHTML = unavailable(pt && pt.note); return; }
    pill(pp, "ok", `${pt.tool_count} tools · ${pt.latency_ms} ms`); $("#pt-count").textContent = pt.tool_count;
    $("#pt-tools").innerHTML = pt.lean_tools.length ? pt.lean_tools.map((t) => `<div><b>${esc(t.name)}</b><br><span class="muted">${esc(t.description)}</span></div>`).join("") : unavailable("no lean_* tools listed on the portal right now");
  },
};
function heroStats() {
  const th = S.tools.lean_list_theorems, df = S.tools.lean_compare_agave;
  if (th && th.data && th.data.total_theorems) $("#hs-theorems").textContent = fmt(th.data.total_theorems);
  if (df && df.data && df.data.cases_total) $("#hs-diff").textContent = (df.data.diverged ? "✗ " : "") + fmt(df.data.cases_total);
  const slot = S.mainnet && S.mainnet.ok ? S.mainnet.slot : null; if (slot) $("#hs-slot").textContent = fmt(slot);
  if (S.portal && S.portal.ok) $("#hs-tools").textContent = fmt(S.portal.tool_count);
}
function renderTopo() {
  const apps = (S.apps && S.apps.apps) || {};
  const st = (a, extra) => (extra === false ? "down" : apps[a] ? (apps[a].running_machines > 0 ? "up" : "idle") : "idle");
  const nodes = [
    ["clawd-live", 380, 30, "this app · SSE hub", st("clawd-live")],
    ["musebook-validator", 40, 140, S.validator && S.validator.ok ? `slot ${fmt(S.validator.status.chain && S.validator.status.chain.cluster_slot)}` : "status unavailable", S.validator && S.validator.ok ? "up" : "down"],
    ["musebook-gossip", 230, 140, S.gossip && S.gossip.ok ? `${fmt(S.gossip.status.latest && S.gossip.status.latest.pulls)} pulls · ${fmt(S.gossip.status.pkts)} in` : "status unavailable", S.gossip && S.gossip.ok ? (S.gossip.status.inbound_gossip ? "up" : "idle") : "down"],
    ["musebook-lean-poc", 420, 140, S.lean && S.lean.ok ? "Lean MCP · ok" : "MCP not polled/unavailable", S.lean && S.lean.ok ? "up" : st("musebook-lean-poc")],
    ["musebook-prover", 610, 140, S.prover && S.prover.running ? "running" : "stopped (not woken)", S.prover && S.prover.running ? "up" : "idle"],
    ["solanaos-lean-proofs", 140, 240, `${apps["solanaos-lean-proofs"] ? apps["solanaos-lean-proofs"].running_machines : "?"} running`, st("solanaos-lean-proofs")],
    ["clawd-three-worlds-ui", 520, 240, `${apps["clawd-three-worlds-ui"] ? apps["clawd-three-worlds-ui"].running_machines : "?"} running`, st("clawd-three-worlds-ui")],
    ["Solana mainnet", 760, 30, S.mainnet && S.mainnet.ok ? `slot ${fmt(S.mainnet.slot)}` : "unavailable", S.mainnet && S.mainnet.ok ? "up" : "down"],
  ];
  const W = 170, H = 46, c = (n) => [n[1] + W / 2, n[2] + H / 2];
  const hub = c(nodes[0]);
  const edges = nodes.slice(1, 5).map((n) => { const [x, y] = c(n); return `<path class="edge ${n[4] === "up" ? "live" : ""}" d="M${hub[0]},${hub[1] + H / 2} C${hub[0]},${(hub[1] + y) / 2} ${x},${(hub[1] + y) / 2} ${x},${y - H / 2}"/>`; });
  const [mx, my] = c(nodes[7]); edges.push(`<path class="edge ${nodes[7][4] === "up" ? "live" : ""}" d="M${hub[0] + W / 2},${hub[1]} L${mx - W / 2},${my}"/>`);
  for (const i of [5, 6]) { const [x, y] = c(nodes[i]); edges.push(`<path class="edge" d="M${hub[0]},${hub[1] + H / 2} C${hub[0]},${y - 60} ${x},${y - 60} ${x},${y - H / 2}"/>`); }
  $("#topo").innerHTML = `<svg viewBox="0 0 960 300">${edges.join("")}${nodes.map((n) => `<g class="node ${n[4]}" transform="translate(${n[1]},${n[2]})"><rect width="${W}" height="${H}" rx="10"/><text x="12" y="19">${esc(n[0])}</text><text class="s" x="12" y="35">${esc(n[3])}</text><circle cx="${W - 14}" cy="14" r="4" fill="${n[4] === "up" ? "#5ef2c2" : n[4] === "down" ? "#ff5c7a" : "#ffcc66"}"/></g>`).join("")}<text class="s" x="12" y="292">${esc(S.apps && S.apps.meaning ? "6PN: " + S.apps.meaning : "")}</text></svg>`;
}

// ------------------------------------------------------------ tools
async function callTool(name, args, btn) {
  if (btn) btn.disabled = true;
  try {
    const r = await fetch("/api/tool", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ name, arguments: args }) });
    const j = await r.json(); if (!r.ok) throw new Error(j.error || "HTTP " + r.status);
    return j;
  } finally { if (btn) btn.disabled = false; }
}
let theorems = [];
function renderTool(name) {
  const t = S.tools[name]; if (!t) return;
  const bad = t.isError || typeof t.data === "string";
  const when = `ran ${ago(t.ran_utc)}${t.ms ? " · " + (t.ms / 1000).toFixed(1) + " s" : ""}`;
  if (name === "lean_list_theorems") {
    if (bad) { pill($("#th-pill"), "bad", "unavailable"); $("#thlist").innerHTML = unavailable(t.data); return; }
    const d = t.data; theorems = d.theorems || [];
    pill($("#th-pill"), "ok", `${fmt(d.total_theorems)} theorems`);
    const pm = Object.entries(d.per_module || {}); const max = Math.max(...pm.map((x) => x[1]), 1);
    $("#modbars").innerHTML = pm.map(([m, n]) => `<div class="modbar" data-m="${esc(m)}"><span>${esc(m)}</span><div class="bar"><i style="width:${(100 * n / max).toFixed(1)}%"></i></div><span>${n}</span></div>`).join("");
    const sel = $("#th-mod"), vf = $("#vf-mod");
    sel.innerHTML = `<option value="">all modules</option>` + pm.map(([m]) => `<option>${esc(m)}</option>`).join("");
    vf.innerHTML = pm.map(([m]) => `<option${m === "Poc.Amm" ? " selected" : ""}>${esc(m)}</option>`).join("");
    const v = d.verification || {};
    const clean = (v.non_standard_axioms_seen_in_audit || []).length === 0;
    pill($("#ax-pill"), clean ? "ok" : "bad", clean ? "standard axioms only" : "non-standard axioms!");
    $("#audit").innerHTML = kv([["sorry gate", esc(v.sorry_gate_transcript)], ["non-standard axioms", clean ? '<span class="ok-t">none</span>' : esc(JSON.stringify(v.non_standard_axioms_seen_in_audit))], ["how", esc(v.how)]]) +
      `<pre class="code" style="margin-top:10px">${esc((v.audit_tail || []).join("\n"))}</pre><p class="muted small">${esc(when)} · ${esc(d.source)}</p>`;
    filterTheorems();
  }
  if (name === "lean_verify_proof") {
    const o = $("#vf-out");
    if (bad) { o.innerHTML = unavailable(t.data); return; }
    const d = t.data;
    o.innerHTML = `<div class="${d.verified ? "ok-t" : "bad-t"}" style="margin:6px 0">${d.verified ? "✓ verified" : "✗ not verified"} · ${esc(d.module)} · ${fmt(d.theorems_checked)} theorems · lean exit ${esc(d.lean_exit_code)} · ${esc(d.seconds)} s</div>` +
      `<table class="t"><tr><th>theorem</th><th>axioms</th></tr>${Object.entries(d.axioms || {}).map(([k, a]) => `<tr><td>${esc(k)}</td><td>${esc(a.join(", ") || "none")}</td></tr>`).join("")}</table>` +
      (d.diagnostics ? `<pre class="code">${esc(d.diagnostics)}</pre>` : "") + `<p class="muted small">${esc(when)}</p>`;
  }
  if (name === "lean_compare_agave") {
    const el = $("#diff");
    if (bad) { pill($("#df-pill"), "bad", "unavailable"); el.innerHTML = unavailable(t.data); return; }
    const d = t.data;
    pill($("#df-pill"), d.diverged ? "bad" : "ok", d.diverged ? "DIVERGED" : `${fmt(d.cases_total)} / ${fmt(d.cases_total)} equal`);
    const rows = (d.result_table_markdown || "").split("\n").slice(2).map((l) => l.split("|").slice(1, -1).map((c) => c.trim().replace(/\*\*/g, "")));
    el.innerHTML = `<table class="t"><tr><th>family</th><th class="n">cases</th><th class="n">equal</th><th class="n">equivalence</th></tr>${rows.map((r) => `<tr><td>${esc(r[0])}</td><td class="n">${esc(r[1])}</td><td class="n">${esc(r[2])}</td><td class="n ${r[3] === "100.00%" ? "ok-t" : "bad-t"}">${esc(r[3])}</td></tr>`).join("")}</table>` +
      (Object.keys(d.divergence_reproducers || {}).length ? `<h4>Minimized divergences</h4><pre class="code">${esc(JSON.stringify(d.divergence_reproducers, null, 2))}</pre>` : "") +
      `<p class="muted small">seed ${esc(d.seed)} · ${esc(when)} · ${esc(d.reference)}</p><p class="muted small">${esc(d.honest_scope)}</p>`;
  }
  if (name === "lean_vote_proof") {
    const el = $("#votes");
    if (bad) { pill($("#vt-pill"), "bad", "unavailable"); el.innerHTML = unavailable(t.data); return; }
    const d = t.data; pill($("#vt-pill"), d.all_pass ? "ok" : "bad", d.all_pass ? "all pass" : "FAILURES");
    el.innerHTML = Object.entries(d.suites || {}).map(([k, s]) => `<div class="suite"><h5><span>${esc(k)}</span><span class="${s.failed ? "bad-t" : "ok-t"}">${s.passed}/${s.passed + s.failed}</span></h5><ul>${(s.output || []).map((o) => `<li class="${o.startsWith("PASS") ? "p" : "f"}">${esc(o.replace(/^(PASS|FAIL) /, ""))}</li>`).join("")}</ul><p class="muted small">sha256 ${esc((s.sha256 || "").slice(0, 16))}…</p></div>`).join("");
    $("#vt-note").textContent = `${d.what_this_is} Not covered: ${d.not_covered} (${when})`;
  }
  if (name === "lean_benchmarks") {
    const el = $("#bench-out");
    if (bad) { pill($("#bn-pill"), "bad", "unavailable"); el.innerHTML = unavailable(t.data); return; }
    const d = t.data; pill($("#bn-pill"), "ok", d.measured_at || "live");
    el.innerHTML = Object.entries(d.results || {}).map(([g, rows]) => { const mx = Math.max(...rows.map((r) => r.rate), 1);
      return `<div class="bgroup"><h5>${esc(g)}</h5>${rows.map((r) => `<div class="brow ${r.impl.startsWith("lsc") ? "lsc" : ""}"><span>${esc(r.impl)}</span><div class="bar"><i style="width:${(100 * r.rate / mx).toFixed(1)}%"></i></div><span class="v">${fmt(r.rate)} ${esc(r.unit)}${r.all_ok ? "" : " ✗"}</span></div>`).join("")}</div>`; }).join("");
    $("#bn-note").textContent = `${d.host ? `${d.host.cpu}, ${d.host.vcpus} vCPU${d.host.shared_vcpu ? " (shared)" : ""}. ` : ""}${d.caveats || ""} (${when})`;
  }
  if (name === "lean_execute_sbpf") showRun(t);
}
function filterTheorems() {
  const q = $("#th-q").value.toLowerCase(), m = $("#th-mod").value;
  const list = theorems.filter((t) => (!m || t.module === m) && (!q || t.name.toLowerCase().includes(q)));
  $("#thlist").innerHTML = list.slice(0, 400).map((t) => `<div><a data-mod="${esc(t.module)}" data-th="${esc(t.name)}" title="verify this theorem live">${esc(t.name)}</a><span>${esc(t.file)}:${esc(t.line)}</span></div>`).join("") || `<div class="muted">no matches</div>`;
}
$("#th-q").addEventListener("input", filterTheorems);
$("#th-mod").addEventListener("change", filterTheorems);
$("#modbars").addEventListener("click", (e) => { const b = e.target.closest(".modbar"); if (b) { $("#th-mod").value = b.dataset.m; filterTheorems(); } });
$("#thlist").addEventListener("click", (e) => { const a = e.target.closest("a[data-th]"); if (!a) return; $("#vf-mod").value = a.dataset.mod; $("#vf-th").value = a.dataset.th; $("#vf-go").click(); $("#vf-out").scrollIntoView({ behavior: "smooth", block: "center" }); });
$("#vf-go").addEventListener("click", async (e) => {
  const args = { module: $("#vf-mod").value }; const th = $("#vf-th").value.trim(); if (th) args.theorem = th;
  $("#vf-out").innerHTML = `<span class="muted">re-importing ${esc(args.module)} with the live Lean toolchain… (~20 s)</span>`;
  try { const r = await callTool("lean_verify_proof", args, e.target); S.tools.lean_verify_proof = r; renderTool("lean_verify_proof"); } catch (err) { $("#vf-out").innerHTML = unavailable(err.message); }
});

// ------------------------------------------------------------ sBPF assembler (the subset the Lean model covers)
const OPS = { mov: [0xb7, 0xbf], add: [0x07, 0x0f], sub: [0x17, 0x1f], mul: [0x27, 0x2f], div: [0x37, 0x3f], mod: [0x97, 0x9f] };
const le = (n, bytes) => { let h = ""; let v = BigInt.asUintN(bytes * 8, BigInt(n)); for (let i = 0; i < bytes; i++) { h += (v & 0xffn).toString(16).padStart(2, "0"); v >>= 8n; } return h; };
const reg = (r) => { const m = /^r(10|[0-9])$/.exec(r); if (!m) throw new Error(`bad register ${r}`); return +m[1]; };
const imm = (s) => { const v = BigInt(s); return v; };
function assemble(src) {
  let hex = "";
  src.split("\n").forEach((line, i) => {
    const l = line.replace(/[;#].*$/, "").trim().toLowerCase(); if (!l) return;
    const [op, ...rest] = l.split(/[\s,]+/).filter(Boolean);
    try {
      if (op === "exit") { hex += "9500000000000000"; return; }
      if (op === "lddw") { const d = reg(rest[0]); const v = BigInt.asUintN(64, imm(rest[1])); hex += "18" + le(d, 1) + "0000" + le(v & 0xffffffffn, 4) + "00000000" + le(v >> 32n, 4); return; }
      const o = OPS[op.replace(/64$/, "")]; if (!o) throw new Error(`unsupported op "${op}"`);
      const d = reg(rest[0]);
      if (/^r\d+$/.test(rest[1])) hex += o[1].toString(16).padStart(2, "0") + le(d | (reg(rest[1]) << 4), 1) + "0000" + "00000000";
      else { const v = imm(rest[1]); if (v > 0xffffffffn || v < -0x80000000n) throw new Error("imm must fit 32 bits (use lddw)"); hex += o[0].toString(16).padStart(2, "0") + le(d, 1) + "0000" + le(v, 4); }
    } catch (e) { throw new Error(`line ${i + 1}: ${e.message}`); }
  });
  return hex;
}
const PRESETS = {
  "6 × 7": "mov r0, 6\nmul r0, 7\nexit",
  "add/sub": "mov r1, 5\nadd r1, 3\nmov r0, r1\nsub r0, 1\nexit",
  "lddw 64-bit": "lddw r0, 0xdeadbeefcafebabe\nexit",
  "wraparound": "lddw r0, 0xffffffffffffffff\nadd r0, 1\nexit",
  "div by zero": "mov r0, 1\ndiv r0, 0\nexit",
  "mod chain": "lddw r2, 1000000007\nmov r0, 123456789\nmul r0, 987654321\nmod r0, r2\nexit",
};
$("#presets").innerHTML = Object.keys(PRESETS).map((k) => `<button data-p="${esc(k)}">${esc(k)}</button>`).join("");
$("#presets").addEventListener("click", (e) => { const b = e.target.closest("button"); if (b) { $("#asm").value = PRESETS[b.dataset.p]; updHex(); } });
$("#asm").value = PRESETS["mod chain"];
function updHex() { try { $("#hex").textContent = assemble($("#asm").value) || "(empty)"; $("#hex").style.color = ""; } catch (e) { $("#hex").textContent = e.message; $("#hex").style.color = "var(--bad)"; } }
$("#asm").addEventListener("input", updHex); updHex();
function showRun(t) {
  const d = t.data;
  if (t.isError || typeof d === "string" || d.status !== "ok") { pill($("#run-pill"), "bad", t.isError || typeof d === "string" ? "rejected" : String(d.status)); $("#regs").innerHTML = unavailable(typeof d === "string" ? d : (d.detail || d.error || JSON.stringify(d)) + " · the Lean semantics reports the fault instead of guessing a result"); $("#run-meta").textContent = d && d.scope ? d.scope : ""; return; }
  pill($("#run-pill"), "ok", `ok · ${d.seconds}s in Lean`);
  $("#regs").innerHTML = Object.entries(d.registers).map(([r, v]) => { const n = BigInt(v); return `<div class="${n ? "nz" : ""}"><span>${esc(r)}</span><b title="${esc(n.toString())}">${esc(v)}</b></div>`; }).join("");
  $("#run-meta").textContent = `r0 = ${BigInt(d.registers.r0).toString()} (decimal) · ${d.instructions_bytes} bytes · ${d.engine}${t.cached ? " · cached" : ""}`;
}
$("#run").addEventListener("click", async (e) => {
  let hex; try { hex = assemble($("#asm").value); } catch (err) { pill($("#run-pill"), "bad", "asm error"); return; }
  pill($("#run-pill"), "warn", "running…");
  try { showRun(await callTool("lean_execute_sbpf", { program_hex: hex }, e.target)); } catch (err) { pill($("#run-pill"), "bad", "unavailable"); $("#regs").innerHTML = unavailable(err.message); }
});
$("#run-diff").addEventListener("click", async (e) => {
  let hex; try { hex = assemble($("#asm").value); } catch (err) { return; }
  location.hash = "#agave"; pill($("#df-pill"), "warn", "running custom program…");
  try { const r = await callTool("lean_compare_agave", { program_hex: hex, cases_per_family: 1 }, e.target); S.tools.lean_compare_agave = r; renderTool("lean_compare_agave"); heroStats(); } catch (err) { $("#diff").innerHTML = unavailable(err.message); }
});
$("#df-go").addEventListener("click", async (e) => {
  const args = { cases_per_family: +$("#df-n").value || 50 }; const sd = $("#df-seed").value; if (sd !== "") args.seed = +sd;
  pill($("#df-pill"), "warn", "running…");
  try { const r = await callTool("lean_compare_agave", args, e.target); S.tools.lean_compare_agave = r; renderTool("lean_compare_agave"); heroStats(); } catch (err) { pill($("#df-pill"), "bad", "unavailable"); $("#diff").innerHTML = unavailable(err.message); }
});
$("#vt-go").addEventListener("click", async (e) => { pill($("#vt-pill"), "warn", "running…"); try { const r = await callTool("lean_vote_proof", { suite: "all" }, e.target); S.tools.lean_vote_proof = r; renderTool("lean_vote_proof"); } catch (err) { pill($("#vt-pill"), "bad", err.message); } });
$("#bn-go").addEventListener("click", async (e) => { pill($("#bn-pill"), "warn", "running…"); try { const r = await callTool("lean_benchmarks", { suite: "crypto" }, e.target); S.tools.lean_benchmarks = r; renderTool("lean_benchmarks"); } catch (err) { pill($("#bn-pill"), "bad", err.message); } });

// ------------------------------------------------------------ MCP snippets
$("#snip-json").textContent = JSON.stringify({ mcpServers: { "clawd-compute": { url: "https://mcp.clawdcompute.us/mcp" }, "lean-solana-client": { url: "https://musebook-lean-poc.fly.dev/mcp" } } }, null, 2);
$("#snip-curl").textContent = `curl -s https://musebook-lean-poc.fly.dev/mcp \\
  -H 'content-type: application/json' \\
  -H 'accept: application/json, text/event-stream' \\
  -d '{"jsonrpc":"2.0","id":1,"method":"tools/call",
       "params":{"name":"lean_list_theorems",
                 "arguments":{"module":"Poc.Amm","limit":20}}}'`;
$("#endpoints").innerHTML = [
  ["Portal (all tools)", "https://mcp.clawdcompute.us/mcp"], ["Lean client MCP (public modes)", "https://musebook-lean-poc.fly.dev/mcp"], ["Operator prover MCP (key required)", "https://lean-mcp.clawdcompute.us/mcp"], ["Lean dashboard", "https://lean.clawdcompute.us"],
  ["Gossip status", "https://gossip.clawdcompute.us/status"], ["Prover API (token-gated)", "https://prover.clawdcompute.us/healthz"], ["Proofs service", "solanaos-lean-proofs.internal (Fly 6PN only)"],
  ["This page · SSE stream", location.origin + "/api/events"], ["This page · JSON snapshot", location.origin + "/api/state"],
].map(([k, v]) => `<tr><td>${esc(k)}</td><td>${/^https?:\/\//.test(v) ? `<a href="${esc(v)}" target="_blank" rel="noopener">${esc(v.replace(/^https?:\/\//, ""))}</a>` : esc(v)}</td></tr>`).join("");
$("#foot").textContent = "Data: Fly 6PN (.internal) status sidecars, the Lean MCP server and a public mainnet RPC. Tool calls are proxied server-side; no tokens reach the browser.";
setInterval(() => { if (S.mainnet) R.mainnet(S.mainnet); }, 10000);
connect();
})();
