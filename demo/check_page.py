#!/usr/bin/env python3
"""The HABIT//CHECK page — cyberpunk terminal UI for the decision engine.
Single self-contained HTML document (inline CSS/JS, no build step)."""

PAGE_HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>HABIT//CHECK — file-upload decision engine</title>
<style>
  :root{ --purple:#9945FF; --green:#14F195; --bg:#050208; --panel:#0b0614; --line:#2a1650; --dim:#8f83b8; --red:#ff4d6d; --amber:#ffb84d; }
  *{ box-sizing:border-box; }
  body{ margin:0; background:var(--bg); color:#e8e2ff; font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace; min-height:100vh;
    background-image:linear-gradient(rgba(153,69,255,.05) 1px,transparent 1px),linear-gradient(90deg,rgba(153,69,255,.05) 1px,transparent 1px);
    background-size:44px 44px; }
  body::after{ content:""; position:fixed; inset:0; pointer-events:none; z-index:50;
    background:repeating-linear-gradient(0deg,rgba(0,0,0,.14) 0 1px,transparent 1px 3px); }
  .wrap{ max-width:1060px; margin:0 auto; padding:28px 18px 80px; }
  h1{ font-size:30px; letter-spacing:2px; margin:0; color:#fff; text-shadow:0 0 18px rgba(153,69,255,.9),0 0 42px rgba(153,69,255,.4); }
  h1 .sl{ color:var(--green); text-shadow:0 0 18px rgba(20,241,149,.8); }
  .sub{ color:var(--dim); margin:8px 0 22px; font-size:13px; line-height:1.6; }
  .sub b{ color:var(--green); font-weight:600; }
  .panel{ background:var(--panel); border:1px solid var(--line); box-shadow:0 0 0 1px rgba(153,69,255,.08),0 0 34px rgba(153,69,255,.10) inset; padding:18px; margin-bottom:18px; position:relative; }
  .panel::before,.panel::after{ content:""; position:absolute; width:14px; height:14px; border:2px solid var(--green); opacity:.85; }
  .panel::before{ top:-2px; left:-2px; border-right:none; border-bottom:none; }
  .panel::after{ bottom:-2px; right:-2px; border-left:none; border-top:none; }
  #drop{ border:1px dashed var(--purple); padding:30px 18px; text-align:center; cursor:pointer; transition:.15s; }
  #drop:hover,#drop.over{ background:rgba(153,69,255,.08); box-shadow:0 0 26px rgba(153,69,255,.25) inset; }
  #drop .big{ font-size:16px; letter-spacing:1px; }
  #drop .hint{ color:var(--dim); font-size:12px; margin-top:8px; }
  button{ background:var(--purple); color:#fff; border:none; font:inherit; letter-spacing:2px; padding:12px 26px; cursor:pointer;
    box-shadow:0 0 18px rgba(153,69,255,.55); text-transform:uppercase; }
  button:disabled{ opacity:.35; box-shadow:none; cursor:default; }
  button.ghost{ background:transparent; border:1px solid var(--green); color:var(--green); box-shadow:0 0 12px rgba(20,241,149,.25); }
  #term{ background:#030106; border:1px solid var(--line); padding:14px; height:240px; overflow:auto; font-size:12.5px; line-height:1.65; white-space:pre-wrap; }
  #term .t{ color:var(--dim); } #term .ok{ color:var(--green); } #term .warn{ color:var(--amber); } #term .bad{ color:var(--red); } #term .stage{ color:var(--purple); filter:brightness(1.5); }
  .card{ border:1px solid var(--line); background:#08040f; padding:14px 16px; margin-bottom:12px; }
  .card h3{ margin:0 0 6px; font-size:14px; letter-spacing:1px; }
  .tag{ display:inline-block; border:1px solid var(--purple); color:#d9c6ff; padding:1px 8px; margin:2px 4px 2px 0; font-size:11px; }
  .tag.uvu{ border-color:var(--amber); color:var(--amber); }
  .tag.gw{ border-color:var(--green); color:var(--green); }
  .tag.dis{ border-color:var(--red); color:var(--red); }
  .kv{ color:var(--dim); font-size:12px; line-height:1.7; } .kv b{ color:#e8e2ff; font-weight:600; }
  .q{ font-size:12px; color:var(--dim); margin:8px 0 2px; } .ans{ font-size:13px; }
  .ans .v{ color:var(--green); text-shadow:0 0 10px rgba(20,241,149,.5); }
  .ans.blocked{ color:var(--amber); }
  table{ width:100%; border-collapse:collapse; font-size:12.5px; }
  th,td{ border:1px solid var(--line); padding:7px 9px; text-align:left; }
  th{ color:var(--green); letter-spacing:1px; font-weight:600; }
  .grade{ font-size:44px; color:var(--green); text-shadow:0 0 22px rgba(20,241,149,.7); }
  .banner{ border:1px solid var(--amber); color:var(--amber); padding:12px 14px; font-size:12.5px; line-height:1.6; margin-bottom:18px; background:rgba(255,184,77,.06); }
  .hidden{ display:none; }
  a{ color:var(--green); }
</style>
</head>
<body>
<div class="wrap">
  <h1>HABIT<span class="sl">//</span>CHECK</h1>
  <p class="sub">FILE-UPLOAD DECISION ENGINE &mdash; drop a <b>UvU Trades decision-log CSV export</b> and the engine grades the
  habits in it, live: deterministic evidence extraction &rarr; typed questions to the <b>Musebook AI gateway</b>
  (<b>/v1/extractions</b> &rarr; <b>/v1/decisions</b>) &rarr; per-trade verdicts with the evidence numbers attached.
  UvU&rsquo;s own flags are shown next to the gateway&rsquo;s judgment &mdash; agreements and disagreements both.</p>

  <div id="gwBanner" class="banner hidden"></div>

  <div class="panel">
    <div id="drop">
      <div class="big">&#9654; DROP CSV HERE OR CLICK TO SELECT</div>
      <div class="hint">UvU Trades &rarr; decision log &rarr; Export CSV. Paper trades only. Nothing leaves this server except the gateway calls.</div>
      <input type="file" id="file" accept=".csv,text/csv" class="hidden">
    </div>
    <div style="margin-top:14px; display:flex; gap:12px; align-items:center; flex-wrap:wrap;">
      <button id="run" disabled>Run check</button>
      <span id="fname" class="kv"></span>
    </div>
  </div>

  <div class="panel">
    <div style="letter-spacing:2px; color:var(--green); margin-bottom:10px;">&#9612; LIVE FEED</div>
    <div id="term"><span class="t">awaiting upload&hellip;</span></div>
  </div>

  <div id="report"></div>
</div>

<script>
const $ = s => document.querySelector(s);
let uploadId = null, fileObj = null;
const term = $('#term');
function log(msg, cls){
  const d = document.createElement('div');
  if(cls) d.className = cls;
  d.innerHTML = '<span class="t">' + new Date().toISOString().slice(11,19) + '</span>  ' + msg;
  term.appendChild(d); term.scrollTop = term.scrollHeight;
}
const drop = $('#drop'), fileIn = $('#file');
drop.onclick = () => fileIn.click();
drop.ondragover = e => { e.preventDefault(); drop.classList.add('over'); };
drop.ondragleave = () => drop.classList.remove('over');
drop.ondrop = e => { e.preventDefault(); drop.classList.remove('over'); if(e.dataTransfer.files[0]) pick(e.dataTransfer.files[0]); };
fileIn.onchange = () => { if(fileIn.files[0]) pick(fileIn.files[0]); };
function pick(f){
  fileObj = f; $('#fname').textContent = f.name + ' — ' + f.size + ' bytes';
  $('#run').disabled = false; log('file selected: ' + f.name, 'ok');
}
$('#run').onclick = async () => {
  if(!fileObj) return;
  $('#run').disabled = true;
  const fd = new FormData(); fd.append('file', fileObj);
  log('uploading&hellip;', 'stage');
  const up = await (await fetch('/check/api/upload', {method:'POST', body:fd})).json();
  if(!up.id){ log('upload failed: ' + JSON.stringify(up), 'bad'); return; }
  uploadId = up.id;
  log('upload ok — id ' + up.id + ' — streaming checks&hellip;', 'ok');
  const es = new EventSource('/check/api/stream?id=' + encodeURIComponent(uploadId));
  es.onmessage = ev => {
    const e = JSON.parse(ev.data);
    if(e.type === 'stage') log('&gt;&gt; ' + e.message, 'stage');
    else if(e.type === 'parsed') log('parsed: ' + e.entries + ' entries (' + e.opens + ' opens / ' + e.closes + ' closes), ' + e.uvu_flagged + ' flagged by UvU', 'ok');
    else if(e.type === 'gateway') log('gateway ' + e.route + ' &rarr; HTTP ' + e.status + (e.blocked ? ' — BLOCKED (auth/payment gate)' : ''), e.blocked ? 'warn' : 'ok');
    else if(e.type === 'verdict') log('entry #' + e.entry.n + ' ' + e.entry.type.toUpperCase() + ' ' + e.entry.symbol + ' — ' +
        e.entry.gateway.map(v => v.qid + '=' + (v.blocked ? 'BLOCKED' : v.answer)).join(', '), e.entry.gateway.some(v=>v.blocked) ? 'warn' : 'ok');
    else if(e.type === 'report'){ renderReport(e.report); }
    else if(e.type === 'done'){ log('check complete.', 'ok'); es.close(); $('#run').disabled = false; }
  };
  es.onerror = () => { log('stream closed', 'warn'); es.close(); $('#run').disabled = false; };
};
function esc(s){ return String(s == null ? '' : s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c])); }
function renderReport(r){
  const b = $('#gwBanner');
  if(r.gateway.blocked){
    b.classList.remove('hidden');
    b.innerHTML = '&#9888; GATEWAY LEG BLOCKED — the gateway refused the decision calls (HTTP 402 x402 / 401: no accepted credential on this server). ' +
      'Deterministic evidence and UvU&rsquo;s own flags are graded below; every gateway verdict is shown as BLOCKED, verbatim from the gateway log. Nothing was simulated.';
  }
  let h = '';
  const o = r.overall || {};
  h += '<div class="panel"><div style="letter-spacing:2px;color:var(--green)">&#9612; OVERALL HABIT GRADE</div>';
  if(o.habit_grade && o.habit_grade.answer != null) h += '<div class="grade">' + esc(o.habit_grade.answer) + '<span style="font-size:16px;color:var(--dim)"> / 100</span></div>';
  else h += '<div class="grade" style="color:var(--amber)">BLOCKED</div>';
  h += '<div class="kv">';
  if(o.verdict_class) h += 'gateway class: <b>' + esc(o.verdict_class.answer != null ? o.verdict_class.answer : 'BLOCKED') + '</b> &nbsp;·&nbsp; ';
  if(o.loss_driven) h += 'loss-driven probability: <b>' + esc(o.loss_driven.answer != null ? o.loss_driven.answer : 'BLOCKED') + '</b><br>';
  h += 'file: <b>' + esc(r.file) + '</b> · sha256 ' + esc((r.sha256||'').slice(0,16)) + '&hellip; · model: <b>' + esc(r.gateway.decisions_model) + '</b></div></div>';

  h += '<div class="panel"><div style="letter-spacing:2px;color:var(--green);margin-bottom:10px">&#9612; PER-TRADE VERDICTS</div>';
  for(const e of r.entries){
    h += '<div class="card"><h3>#' + e.n + ' ' + esc(e.type.toUpperCase()) + ' ' + esc(e.symbol) +
      ' <span style="color:var(--dim)">$' + esc(e.size_usd) + (e.pnl_usd != null ? ' · P&amp;L $' + esc(e.pnl_usd) : '') + '</span></h3>';
    h += '<div class="kv">' + esc(e.timestamp) + (e.reason ? ' · reason: <b>' + esc(e.reason) + '</b>' : '') +
      (e.exit_plan ? ' · exit plan: <b>' + esc(e.exit_plan) + '</b>' : '') + '</div>';
    if(e.uvu_flags.length) h += '<div>' + e.uvu_flags.map(f => '<span class="tag uvu">UVU · ' + esc(f.category) + '</span>').join('') + '</div>' +
      e.uvu_flags.map(f => '<div class="kv">&#9656; ' + esc(f.text) + '</div>').join('');
    else h += '<div class="kv">UvU flags: none</div>';
    const ev = e.evidence || {};
    const evKeys = Object.keys(ev);
    if(evKeys.length) h += '<div class="kv">evidence: ' + evKeys.map(k => '<b>' + esc(k) + '</b> ' + esc(JSON.stringify(ev[k]))).join(' · ') + '</div>';
    for(const v of e.gateway){
      h += '<div class="q">GATEWAY · ' + esc(v.qid) + ' (' + esc(v.type) + ')</div>';
      if(v.blocked || v.answer == null) h += '<div class="ans blocked">verdict: ' + (v.status === 0 ? 'UNREACHABLE — transport error' : 'BLOCKED — gateway HTTP ' + esc(v.status)) + '</div>';
      else h += '<div class="ans">verdict: <span class="v">' + esc(v.answer) + '</span></div>';
    }
    const ag = e.agreement || {};
    const agKeys = Object.keys(ag);
    if(agKeys.length) h += '<div style="margin-top:6px">' + agKeys.map(k => {
      const a = ag[k];
      const cls = a === 'both-flag' ? 'gw' : (a === 'uvu-only' || a === 'gateway-only') ? 'dis' : 'gw';
      return '<span class="tag ' + cls + '">' + esc(k) + ': ' + esc(a) + '</span>';
    }).join('') + '</div>';
    h += '</div>';
  }
  h += '</div>';

  const cats = r.comparison || {};
  const ckeys = Object.keys(cats);
  if(ckeys.length){
    h += '<div class="panel"><div style="letter-spacing:2px;color:var(--green);margin-bottom:10px">&#9612; UVU FLAGS vs GATEWAY JUDGMENT</div><table><tr><th>habit</th><th>both flag</th><th>UvU only</th><th>gateway only</th><th>both clear</th><th>gateway n/a</th></tr>';
    for(const k of ckeys){ const c = cats[k];
      h += '<tr><td>' + esc(k) + '</td><td>' + c['both-flag'] + '</td><td>' + c['uvu-only'] + '</td><td>' + c['gateway-only'] + '</td><td>' + c['both-clear'] + '</td><td>' + c['gateway-unavailable'] + '</td></tr>'; }
    h += '</table></div>';
  }
  $('#report').innerHTML = h;
  window.scrollTo({top: document.body.scrollHeight, behavior:'smooth'});
}
</script>
</body>
</html>
"""
