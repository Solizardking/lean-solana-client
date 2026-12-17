#!/usr/bin/env python3
"""Lean Solana client MCP server (streamable HTTP, JSON responses). stdlib only.

Every tool runs a real command or reads real files baked into this image. Nothing is
simulated: when something cannot be produced it returns an MCP tool error that says so.

  POST /mcp      JSON-RPC 2.0 (initialize, tools/list, tools/call, ping)
  GET  /         dashboard (live data from the same tool functions)
  GET  /healthz  liveness
  GET  /poc/...  static PoC pages from solanaOS-lean (poc/web)
"""
import json, os, re, socket, struct, subprocess, sys, tempfile, threading, time, hashlib, glob, shutil, uuid, html
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

SOS = os.environ.get("SOS_DIR", "/opt/lean/sos")
LSC = os.environ.get("LSC_DIR", "/opt/lean/lsc")
DIFF = os.environ.get("DIFF_BIN", "/opt/lean/bin/sbpf-diff")
EVID = os.environ.get("EVIDENCE_DIR", "/opt/lean/evidence")
TOKEN = os.environ.get("LEAN_MCP_TOKEN", "")
PORT = int(os.environ.get("PORT", "8080"))
ELAN = os.environ.get("ELAN_HOME", "/opt/elan")
T0 = time.time()
HEAVY = threading.Semaphore(int(os.environ.get("HEAVY_SLOTS", "2")))
PROTOCOL = "2025-06-18"
SUPPORTED = ("2025-06-18", "2025-03-26", "2024-11-05")

def sh_env():
    e = {k: v for k, v in os.environ.items() if k not in ("LEAN_MCP_TOKEN",) and not k.startswith("FLY_")}
    tcs = sorted(glob.glob(f"{ELAN}/toolchains/*/bin"))
    e["PATH"] = ":".join(tcs + [f"{ELAN}/bin", "/usr/local/bin", "/usr/bin", "/bin"])
    e["HOME"] = "/tmp"
    e["ELAN_HOME"] = ELAN
    return e

def run(cmd, cwd=None, inp=None, timeout=60, env=None):
    t = time.time()
    try:
        p = subprocess.run(cmd, cwd=cwd, input=inp, capture_output=True, timeout=timeout, env=env or sh_env())
        return dict(rc=p.returncode, out=p.stdout.decode("utf-8", "replace"), err=p.stderr.decode("utf-8", "replace"), secs=round(time.time() - t, 3))
    except subprocess.TimeoutExpired:
        return dict(rc=-1, out="", err=f"timeout after {timeout}s", secs=round(time.time() - t, 3), timeout=True)
    except FileNotFoundError as e:
        return dict(rc=-2, out="", err=f"missing executable: {e}", secs=0.0)

class ToolError(Exception):
    pass

def read(path, default=None):
    try:
        with open(path, "r", errors="replace") as f:
            return f.read()
    except OSError:
        return default

def buildinfo():
    try:
        return json.loads(read("/opt/lean/build-info.json", "{}"))
    except Exception:
        return {}

# ---------------------------------------------------------------- theorems
THM_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(private\s+|protected\s+|noncomputable\s+)*(theorem|lemma)\s+([^\s:({\[]+)")
NS_OPEN = re.compile(r"^\s*namespace\s+(\S+)")
NS_END = re.compile(r"^\s*end\s*(\S*)\s*$")
SORRY_RE = re.compile(r"\bsorry\b")

def scan_theorems():
    out = []
    for root in ("Poc", "Sbpf", "proofs"):
        for path in sorted(glob.glob(f"{SOS}/{root}/**/*.lean", recursive=True)):
            mod = os.path.relpath(path, SOS)[:-5].replace("/", ".")
            ns, sorry = [], 0
            for ln, line in enumerate((read(path, "") or "").splitlines(), 1):
                code = line.split("--")[0]
                m = NS_OPEN.match(code)
                if m:
                    ns.append(m.group(1)); continue
                m = NS_END.match(code)
                if m and ns and (not m.group(1) or ns[-1] == m.group(1)):
                    ns.pop(); continue
                if SORRY_RE.search(code):
                    sorry += 1
                m = THM_RE.match(code)
                if m:
                    name = m.group(3); priv = "private" in (m.group(1) or "")
                    full = ".".join(ns + [name]) if not name.startswith("_root_") else name[6:]
                    out.append(dict(module=mod, name=full, line=ln, file=os.path.relpath(path, SOS), private=priv))
            for t in out:
                if t["module"] == mod:
                    t.setdefault("module_sorry_occurrences", sorry)
    return out

def tool_list_theorems(a):
    module = a.get("module"); query = (a.get("query") or "").lower()
    limit = max(1, min(int(a.get("limit", 100)), 1000))
    ts = scan_theorems()
    sel = [t for t in ts if (not module or t["module"] == module or t["module"].startswith(module + ".")) and (not query or query in t["name"].lower())]
    by = {}
    for t in ts:
        by[t["module"]] = by.get(t["module"], 0) + 1
    audit = read(f"{EVID}/axiom-audit.txt", "")
    sorry_gate = read(f"{EVID}/sorry-gate.txt", "").strip()
    bad_axioms = sorted(set(re.findall(r"\b(sorryAx|[A-Za-z_.]*ofReduceBool|Lean\.trustCompiler)\b", audit)))
    return dict(
        source="theorem declarations parsed from the shipped Lean sources (solanaOS-lean " + buildinfo().get("sos_commit", "?") + ")",
        total_theorems=len(ts), matching=len(sel), returned=min(len(sel), limit),
        per_module=dict(sorted(by.items())),
        theorems=sel[:limit],
        verification=dict(
            how="`lake build` (Lean kernel checks every declaration) and scripts/check-axioms.sh ran during the image build; the image build fails if either fails",
            sorry_gate_transcript=sorry_gate or "not recorded",
            axiom_audit_lines=len([l for l in audit.splitlines() if l.strip()]),
            non_standard_axioms_seen_in_audit=bad_axioms,
            audit_tail=audit.strip().splitlines()[-6:],
        ),
        note="Names come from a source scan (namespace-aware, but a macro-generated theorem would be missed). Use lean_verify_proof with a name to have the kernel report its axioms live.",
    )

# ---------------------------------------------------------------- verify
SAFE_MOD = re.compile(r"^(Poc|Sbpf|proofs)(\.[A-Za-z0-9_]+)+$")
SAFE_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*$")

def lean_env():
    e = sh_env()
    e["LEAN_PATH"] = f"{SOS}/.lake/build/lib/lean"
    return e

def tool_verify_proof(a, authed):
    module = a.get("module"); theorem = a.get("theorem"); source = a.get("source")
    if source is not None:
        if not authed:
            raise ToolError("unauthorized: checking arbitrary Lean source executes code on this machine, so it needs `Authorization: Bearer <token>`. Public callers can verify shipped theorems with {module, theorem}.")
        if len(source) > 50000:
            raise ToolError("source too large (50000 chars max)")
        with HEAVY_ACQ() as ok:
            if not ok: raise ToolError("busy: all verification slots in use, retry shortly")
            with tempfile.TemporaryDirectory() as d:
                p = os.path.join(d, "Snippet.lean")
                names = [m.group(3) for m in (THM_RE.match(l) for l in source.splitlines()) if m]
                extra = "".join(f"\n#print axioms {n}" for n in names if SAFE_NAME.match(n))
                with open(p, "w") as f:
                    f.write(source + "\n" + extra + "\n")
                r = run(["lean", "--threads=1", p], cwd=d, timeout=int(a.get("timeout_s", 60)) if int(a.get("timeout_s", 60)) <= 120 else 120, env=lean_env())
        text = r["out"] + r["err"]
        has_sorry = bool(re.search(r"declaration uses 'sorry'|sorryAx", text)) or bool(SORRY_RE.search(re.sub(r"--.*", "", source)))
        verified = r["rc"] == 0 and not has_sorry and not r.get("timeout")
        return dict(mode="source", verified=verified, lean_exit_code=r["rc"], uses_sorry=has_sorry, seconds=r["secs"], diagnostics=text[-6000:],
                    lean=run(["lean", "--version"])["out"].strip(),
                    meaning="verified=true means `lean` elaborated and kernel-checked the whole file with exit 0 and no sorry. It says nothing about whether the statement is the one you intended.")
    if not module or not SAFE_MOD.match(module):
        raise ToolError("provide either `source` (needs bearer token) or `module` (e.g. Poc.Amm) with optional `theorem`")
    modfile = os.path.join(SOS, module.replace(".", "/") + ".lean")
    if not os.path.exists(modfile):
        raise ToolError(f"unknown module {module}: no such file in the shipped sources")
    olean = os.path.join(SOS, ".lake/build/lib/lean", module.replace(".", "/") + ".olean")
    if not os.path.exists(olean):
        raise ToolError(f"module {module} has no compiled .olean in this image (executables with `main` are not importable)")
    if theorem is not None and not SAFE_NAME.match(theorem):
        raise ToolError("invalid theorem name")
    thms = [t for t in scan_theorems() if t["module"] == module and not t.get("private")]
    if theorem and theorem not in [t["name"] for t in thms]:
        raise ToolError(f"{theorem} is not a theorem declared in {module} (source scan)")
    targets = [theorem] if theorem else [t["name"] for t in thms][:int(a.get("max_theorems", 400))]
    body = f"import {module}\nopen {module.rsplit('.',1)[0]} in\n" if False else f"import {module}\n"
    body += "".join(f"#print axioms {n}\n" for n in targets)
    with HEAVY_ACQ() as ok:
        if not ok: raise ToolError("busy: all verification slots in use, retry shortly")
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "Check.lean")
            with open(p, "w") as f: f.write(body)
            r = run(["lean", "--threads=1", p], cwd=d, timeout=90, env=lean_env())
    text = r["out"] + r["err"]
    std = {"propext", "Classical.choice", "Quot.sound"}
    per = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]|'([^']+)' does not depend on any axioms", text):
        if m.group(1):
            per[m.group(1)] = [x.strip() for x in m.group(2).split(",") if x.strip()]
        else:
            per[m.group(3)] = []
    nonstd = {k: [x for x in v if x not in std] for k, v in per.items() if any(x not in std for x in v)}
    unresolved = [n for n in targets if n not in per and not any(k.endswith("." + n) or k == n for k in per)]
    ok_ = r["rc"] == 0 and not nonstd and not unresolved and bool(per)
    return dict(mode="shipped-module", module=module, verified=ok_, theorems_checked=len(per), lean_exit_code=r["rc"], seconds=r["secs"],
                non_standard_axioms=nonstd, unresolved_names=unresolved,
                axioms={k: v for k, v in list(per.items())[:200]},
                diagnostics=(text[-3000:] if not ok_ else ""),
                meaning="The module's .olean was produced by `lake build` (kernel-checked at image build). This call re-imports it with the live Lean toolchain and prints each theorem's axiom dependencies; verified=true needs exit 0, every name resolved, and only propext/Classical.choice/Quot.sound.")

class HEAVY_ACQ:
    def __enter__(self):
        self.ok = HEAVY.acquire(timeout=20); return self.ok
    def __exit__(self, *x):
        if self.ok: HEAVY.release()

# ---------------------------------------------------------------- sbpf / agave
HEX_RE = re.compile(r"^[0-9a-fA-F]+$")
ORACLE = lambda: f"{SOS}/.lake/build/bin/sbpf-oracle"

def clean_hex(h):
    h = re.sub(r"\s+", "", h or "")
    if h.startswith("0x"): h = h[2:]
    if not h or not HEX_RE.match(h) or len(h) % 16 != 0 or len(h) > 8192:
        raise ToolError("program_hex must be hex bytes of sBPF instructions: a multiple of 8 bytes (16 hex chars), at most 4096 bytes")
    return h.lower()

def parse_state(s):
    s = s.strip()
    if s.startswith("ok:"):
        regs = s[3:].split(",")
        return dict(status="ok", registers={f"r{i}": "0x" + v for i, v in enumerate(regs)})
    return dict(status="fault", detail=s)

def tool_execute_sbpf(a):
    h = clean_hex(a.get("program_hex"))
    with HEAVY_ACQ() as ok:
        if not ok: raise ToolError("busy, retry shortly")
        r = run([ORACLE(), "eval", h], timeout=20)
    if r["rc"] != 0:
        raise ToolError("Lean sBPF semantics could not decode/run this program: " + (r["err"].strip() or r["out"].strip() or f"exit {r['rc']}"))
    res = parse_state(r["out"])
    res.update(engine="Sbpf.run (solanaOS-lean Sbpf/Program.lean over Alu64.lean), executed natively by the sbpf-oracle binary built from source in this image",
               seconds=r["secs"], program_hex=h, instructions_bytes=len(h) // 2,
               scope="Straight-line programs: lddw, mov64, ALU64 add/sub/mul/div/mod (reg+imm), exit. Jumps, calls, syscalls, memory loads/stores, ALU32 and SBPF v2+ are not modelled yet and are rejected as undecodable, not guessed.")
    return res

def tool_compare_agave(a):
    n = max(1, min(int(a.get("cases_per_family", 200)), 2000)); seed = int(a.get("seed", int(time.time()) % 100000))
    prog = a.get("program_hex")
    if not os.path.exists(DIFF):
        raise ToolError("not available: the solana-sbpf reference diff binary is not present in this image")
    with HEAVY_ACQ() as ok:
        if not ok: raise ToolError("busy, retry shortly")
        if prog:
            h = clean_hex(prog)
            ev = run([ORACLE(), "eval", h], timeout=20)
            if ev["rc"] != 0:
                raise ToolError("Lean side cannot decode this program: " + ev["err"].strip())
            cases = f"custom\t{h}\t{ev['out'].strip()}\n".encode()
        else:
            g = run([ORACLE(), "gen", str(n), str(seed)], timeout=60)
            if g["rc"] != 0 and not g["out"]:
                raise ToolError("oracle generator failed: " + g["err"][-300:])
            cases = g["out"].encode()
        with tempfile.TemporaryDirectory() as d:
            r = run([DIFF, ORACLE(), d], inp=cases, timeout=240)
            repro = {fn: read(os.path.join(d, fn), "")[:1500] for fn in os.listdir(d)[:5]}
    table = r["out"].strip()
    return dict(
        reference="solana-sbpf 0.13.1 interpreter (the VM Agave's program runtime runs), SBPF v0, RequisiteVerifier — compiled from the pinned crate in this image",
        lean_side="Sbpf.run via sbpf-oracle", seed=None if prog else seed, cases_per_family=None if prog else n, cases_total=cases.count(b"\n"),
        diverged=r["rc"] != 0, exit_code=r["rc"], seconds=r["secs"], result_table_markdown=table[-6000:], divergence_reproducers=repro if r["rc"] != 0 else {},
        honest_scope="This is a sampled differential test against the solana-sbpf interpreter, not against a full Agave validator or LiteSVM, and not a proof of refinement. Observables: r0-r9 after exit, or the fault kind.")

# ---------------------------------------------------------------- vote
VOTE_SUITES = {"vote": "vote_vectors", "tower": "tower_vectors", "init": "init_vectors", "switch": "switch_vectors"}

def tool_vote_proof(a):
    which = a.get("suite", "all")
    names = list(VOTE_SUITES) if which == "all" else [which]
    if any(n not in VOTE_SUITES for n in names):
        raise ToolError("suite must be one of: all, " + ", ".join(VOTE_SUITES))
    results = {}
    for n in names:
        exe = f"{LSC}/out/{VOTE_SUITES[n]}"
        if not os.path.exists(exe):
            results[n] = dict(status="not available", reason=f"{exe} is not in this image")
            continue
        r = run([exe], cwd=LSC, timeout=60)
        lines = [l for l in (r["out"] + r["err"]).splitlines() if l.strip()]
        passed = [l for l in lines if l.startswith("PASS ")]
        failed = [l for l in lines if l.startswith("FAIL")]
        results[n] = dict(status="pass" if r["rc"] == 0 and passed and not failed else "FAIL", exit_code=r["rc"], passed=len(passed), failed=len(failed),
                          output=lines[-30:], sha256=hashlib.sha256(open(exe, "rb").read()).hexdigest(), seconds=r["secs"])
    allok = all(v.get("status") == "pass" for v in results.values())
    return dict(all_pass=allok, suites=results,
                what_this_is="Executes the lsc-compiled (pure Lean) vote-program encoder / tower / init / switch test binaries live. Their expected bytes come from Agave's own Rust crates (fixtures) and hand-built bincode (see PHASE5-VOTING.md). These are byte-exact conformance vectors, not a formal proof of voting safety.",
                not_covered="Tower fork-choice replay against live mainnet and the safety of voting on a live cluster are not proven here. Voting on mainnet is dry-run in the deployed validator app.")

# ---------------------------------------------------------------- benchmarks
CC = 0
MiB = 1 << 20

def parse_cr(out):
    rows = []
    for l in out.splitlines():
        p = l.split()
        if len(p) >= 6 and p[0] == "CR":
            rows.append((int(p[2]), int(p[3]), int(p[4]), p[5]))
    return rows

def cpu_flags():
    t = read("/proc/cpuinfo", "")
    m = re.search(r"^flags\s*:(.*)$", t, re.M)
    return set((m.group(1) if m else "").split()), (re.search(r"model name\s*:\s*(.*)", t) or [None, "unknown"])[1]

def bench_one(label, cmd, inp=b"", batches=3, unit="MB/s", per="bytes"):
    r = run(cmd, input=None, inp=inp, timeout=90) if False else run(cmd, inp=inp, timeout=90)
    rows = parse_cr(r["out"])
    if r["rc"] != 0 or not rows:
        return dict(impl=label, status="error", detail=(r["err"] or r["out"])[-200:])
    best = None
    for units, ns, ok, hx in rows:
        if ns <= 0: continue
        rate = units / (ns / 1e9)
        best = max(best or 0, rate)
    allok = all((ok == units) if hx == "-" else (ok == 1) for units, _, ok, hx in rows) if rows else False
    val = best / 1e6 if per == "bytes" else best
    return dict(impl=label, best_of_batches=len(rows), rate=round(val, 2), unit=unit if per == "bytes" else "ops/s", all_ok=allok)

def tool_benchmarks(a):
    sel = a.get("suite", "crypto")
    if sel not in ("crypto",):
        raise ToolError("suite must be 'crypto' (SHA-256/SHA-512/ed25519 verify+sign, lsc vs openssl vs libsodium). Ring/IPC and QUIC benchmarks need dedicated cores and are not run live here.")
    flags, cpu = cpu_flags()
    bd = f"{LSC}/demo"
    live = f"{LSC}/out/live_crypto"
    if not os.path.exists(live):
        raise ToolError("not available: live_crypto binary missing from image")
    sys.path.insert(0, bd)
    import importlib
    try:
        edrecord = importlib.import_module("edrecord"); REC = edrecord.record()
    except Exception as e:
        raise ToolError(f"edrecord helper unavailable: {e}")
    nb = 3
    def lsc(kind, ln, reps, rec=b""):
        return [live], struct.pack("<8Q", kind, ln, reps, nb, CC, 0, 0, 0) + rec
    def base(kind, ln, reps):
        return [sys.executable, f"{bd}/baselines.py", kind, str(ln), str(reps), str(nb), str(CC)], b""
    plan = [
        ("sha256", "MB/s", "bytes", [("lsc scalar", lsc(5, MiB, 6)), ("lsc SHA-NI", lsc(6, MiB, 6) if "sha_ni" in flags else None), ("openssl (hashlib)", base("sha256-openssl", MiB, 40))]),
        ("sha512", "MB/s", "bytes", [("lsc scalar", lsc(2, MiB, 6)), ("openssl (hashlib)", base("sha512-openssl", MiB, 30))]),
        ("ed25519 verify", "ops/s", "ops", [("lsc", lsc(3, 0, 100, REC)), ("openssl (pyca)", base("ed-verify-openssl", 0, 400)), ("libsodium (PyNaCl)", base("ed-verify-sodium", 0, 800))]),
        ("ed25519 sign", "ops/s", "ops", [("lsc", lsc(4, 0, 80, REC)), ("openssl (pyca)", base("ed-sign-openssl", 0, 1000)), ("libsodium (PyNaCl)", base("ed-sign-sodium", 0, 1500))]),
    ]
    with HEAVY_ACQ() as ok:
        if not ok: raise ToolError("busy, retry shortly")
        res = {}
        for name, unit, per, impls in plan:
            rows = []
            for label, cmd in impls:
                if cmd is None:
                    rows.append(dict(impl=label, status="skipped", detail="CPU lacks required feature (sha_ni)")); continue
                rows.append(bench_one(label, cmd[0], cmd[1], per=per, unit=unit))
            res[name] = rows
    return dict(host=dict(cpu=cpu, vcpus=os.cpu_count(), shared_vcpu=True, sha_ni="sha_ni" in flags, avx2="avx2" in flags), measured_at=time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime()),
                batches_per_row=nb, results=res,
                caveats="Live short runs on a shared-vCPU Fly machine: noisy and not comparable to the repo's published quiet-host numbers (evidence/bench-*.txt). Baselines are Python bindings (hashlib/pyca/PyNaCl) so per-call overhead slightly understates openssl/libsodium on the ed25519 rows. 'all_ok' means every batch's output matched the implementation's own check bits.",
                reference_run=(read(f"{LSC}/evidence/bench-2026-11-28.txt", "") or "")[:0] or "see evidence/bench-2026-11-28.txt in the repo")

# ---------------------------------------------------------------- status
def resolve6(host):
    try:
        return sorted({r[4][0] for r in socket.getaddrinfo(host, None, socket.AF_INET6)})
    except Exception as e:
        return None

def http_probe(url, timeout=2.5):
    import urllib.request
    try:
        with urllib.request.urlopen(url, timeout=timeout) as r:
            body = r.read(20000).decode("utf-8", "replace")
            try: return dict(reachable=True, http_status=r.status, body=json.loads(body))
            except Exception: return dict(reachable=True, http_status=r.status, body_head=body[:200])
    except Exception as e:
        return dict(reachable=False, error=f"{type(e).__name__}: {str(e)[:100]}")

PEERS = {
    "musebook-gossip": "http://musebook-gossip.internal:8080/status.json",
    "musebook-validator": "http://musebook-validator.internal:8080/status.json",
    "musebook-prover": None,
    "solanaos-lean-proofs": None,
}

def tool_status(a):
    bi = buildinfo()
    lv = run(["lean", "--version"], timeout=15)
    peers = {}
    for app, url in PEERS.items():
        addrs = resolve6(f"{app}.internal")
        d = dict(private_dns=f"{app}.internal", resolves=bool(addrs), aaaa=addrs[:3] if addrs else None,
                 meaning_of_resolves="Fly's .internal DNS only lists machines that are currently running")
        if url and addrs:
            d["status_endpoint"] = http_probe(url, timeout=10 if "validator" in app else 5)
        elif url:
            d["status_endpoint"] = dict(reachable=False, error="no running machine")
        else:
            d["status_endpoint"] = "none exposed by this app"
        peers[app] = d
    cpu = run([f"{LSC}/out/live_crypto"], inp=struct.pack("<8Q", 7, 0, 1, 1, CC, 0, 0, 0), timeout=10) if os.path.exists(f"{LSC}/out/live_crypto") else None
    feats = None
    if cpu:
        for l in cpu["out"].splitlines():
            p = l.split()
            if len(p) >= 3 and p[0] == "CR": feats = int(p[2])
    names = ["AES-NI", "PCLMULQDQ", "AVX", "AVX2", "SHA-NI", "AVX512F", "AVX512DQ", "AVX512-IFMA", "AVX512BW", "AVX512VL", "VAES", "VPCLMULQDQ"]
    def _ep(app):
        e = peers[app]["status_endpoint"]
        return e["body"] if isinstance(e, dict) and e.get("reachable") and isinstance(e.get("body"), dict) else None
    g, v = _ep("musebook-gossip"), _ep("musebook-validator")
    sync = dict(
        gossip=dict(source="http://musebook-gossip.internal:8080/status.json (private 6PN)", capture_running=g.get("capture_running"), advertise_ip=g.get("advertise_ip"),
                    peers_seen=g.get("peers"), inbound_packets=g.get("pkts"), inbound_gossip=g.get("inbound_gossip"), latest_counters=g.get("latest"),
                    warnings=(g.get("capture") or {}).get("warnings"), milestones=(g.get("capture") or {}).get("milestones"))
        if g else "not available: musebook-gossip status endpoint unreachable over .internal right now (" + json.dumps(peers["musebook-gossip"]["status_endpoint"], default=str)[:160] + ")",
        validator=dict(source="http://musebook-validator.internal:8080/status.json (private 6PN)", mode=v.get("mode"), vote_loop_running=v.get("vote_loop_running"),
                       rpc_fallback_configured=v.get("rpc_fallback_configured"), chain=v.get("chain"), chain_error=v.get("chain_error"))
        if v else "not available: musebook-validator status endpoint unreachable over .internal right now (" + json.dumps(peers["musebook-validator"]["status_endpoint"], default=str)[:160] + ")",
    )
    ev = {}
    for fn in ("vote-tests.txt", "sorry-gate.txt"):
        t = read(f"{EVID}/{fn}", "")
        if t: ev[fn] = t.strip().splitlines()[-8:]
    return dict(
        ok=True, service="lean-solana-client MCP", uptime_s=int(time.time() - T0), now_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        toolchain=lv["out"].strip() or lv["err"].strip(), build=bi, machine=dict(fly_app=os.environ.get("FLY_APP_NAME"), region=os.environ.get("FLY_REGION"), machine_id=os.environ.get("FLY_MACHINE_ID")),
        lsc_cpu_features=[n for i, n in enumerate(names) if feats is not None and feats >> i & 1] if feats is not None else "probe unavailable",
        artifacts={f: (read(f"{LSC}/out/{f}.sha256", "") or "").strip()[:80] for f in ("lsc-vote", "gossip")} | {n: hashlib.sha256(open(f"{LSC}/out/{b}", "rb").read()).hexdigest()[:16] for n, b in VOTE_SUITES.items() if os.path.exists(f"{LSC}/out/{b}")},
        build_time_evidence=ev, peers=peers, sync=sync,
        client_phases="P0-P2 done; P3 gossip client v1 done; P5 voting slice 1-2 in progress (see README). This server reports what runs here; it does not claim a synced validator.",
    )

# ---------------------------------------------------------------- fleet status
# Per-service read-only status for the whole Lean Fly fleet. Channels, in order of
# preference: the app's own status sidecar over Fly 6PN (.internal), a conventional
# health path over 6PN, then .internal DNS presence alone. Nothing here can start a
# machine: DNS resolution and direct-6PN HTTP both bypass fly-proxy, and no public
# URL is ever probed (a public request would auto-start an auto-stopped app and keep
# it awake). Anything unreachable is reported as unreachable, never guessed.
FLEET = {
    "musebook-validator": dict(
        role="Lean mainnet validator / vote stack (status sidecar)",
        status_url="http://musebook-validator.internal:8080/status.json",
        health_url="http://musebook-validator.internal:8080/healthz",
        public_url=None),
    "musebook-gossip": dict(
        role="Solana gossip capture / client node (status sidecar)",
        status_url="http://musebook-gossip.internal:8080/status.json",
        health_url=None,
        public_url="https://gossip.clawdcompute.us"),
    "musebook-prover": dict(
        role="DeepSeek-Prover-V2-7B proving API (llama.cpp, token-gated)",
        status_url=None, health_url=None,
        public_url="https://prover.clawdcompute.us",
        note="The prover API listens on IPv4 only, so its /healthz cannot be probed over 6PN; its public /healthz exists but probing it from here would auto-start the machine and keep it awake, so this tool reports DNS presence only."),
    "solanaos-lean-proofs": dict(
        role="solanaOS-lean proofs service",
        status_url=None, health_url="http://solanaos-lean-proofs.internal:8080/healthz",
        public_url=None,
        note="No documented status endpoint; only the conventional /healthz path is probed over 6PN."),
    "musebook-lean-poc": dict(
        role="This Lean MCP service",
        status_url=None, health_url=None,
        public_url="https://lean-mcp.clawdcompute.us/mcp", self=True),
    "clawd-lean-web": dict(
        role="Lean client front end (lean.clawdcompute.us, SSE status hub)",
        status_url=None, health_url=None,
        public_url="https://lean.clawdcompute.us"),
}

def fleet_entry(app):
    spec = FLEET[app]
    addrs = resolve6(f"{app}.internal")
    d = dict(app=app, role=spec["role"], private_dns=f"{app}.internal",
             running=bool(addrs), running_machines=len(addrs) if addrs else 0,
             aaaa=addrs[:3] if addrs else None,
             meaning_of_running="Fly's .internal DNS only lists machines that are currently running; resolving never wakes a stopped machine",
             public_url=spec.get("public_url"))
    if spec.get("note"): d["note"] = spec["note"]
    if spec.get("self"):
        d["running"] = True  # this tool is answering, so the service is up by definition
        d["running_machines"] = len(addrs) if addrs else None
        d["status"] = dict(service="lean-solana-client MCP", uptime_s=int(time.time() - T0),
                           machine=dict(fly_app=os.environ.get("FLY_APP_NAME"), region=os.environ.get("FLY_REGION"), machine_id=os.environ.get("FLY_MACHINE_ID")))
        return d
    if not addrs:
        if spec.get("status_url") or spec.get("health_url"):
            d["status"] = dict(reachable=False, error="no running machine (does not resolve on .internal)")
        return d
    if spec.get("status_url"):
        d["status"] = http_probe(spec["status_url"], timeout=10 if "validator" in app else 5)
    if spec.get("health_url"):
        d["healthz"] = http_probe(spec["health_url"], timeout=5)
    return d

def tool_fleet_status(a):
    fleet = {app: fleet_entry(app) for app in FLEET}
    return dict(ok=True, checked_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                summary={app: ("running" if e["running"] else "not running") for app, e in fleet.items()},
                fleet=fleet,
                channels="status sidecars + .internal DNS over Fly 6PN, read from inside musebook-lean-poc; these checks never wake a stopped app")

def tool_peer_status(app):
    def f(a):
        d = fleet_entry(app)
        d["ok"] = True
        d["checked_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        return d
    return f

# ---------------------------------------------------------------- MCP wiring
def obj(props, req=()):
    return {"type": "object", "properties": props, "required": list(req), "additionalProperties": False}

TOOLS = [
    dict(name="lean_client_status", title="Lean client status", description="Health of the Lean Solana client service: toolchain, build commit, artifact hashes, CPU features, and live reachability/status of the other Fly apps (gossip, validator, prover) over the private 6PN network. Reports 'not available' for any peer that exposes no status endpoint.",
         inputSchema=obj({}), fn=lambda a, au: tool_status(a), ro=True),
    dict(name="lean_list_theorems", title="List proved theorems", description="List the kernel-checked theorems in the solanaOS-lean Poc/, Sbpf/ and proofs/ modules with module/line, per-module counts, and the sorry-gate / axiom-audit transcripts from the image build. Optional filters: module, query, limit.",
         inputSchema=obj({"module": {"type": "string", "description": "e.g. Poc.Amm or Sbpf"}, "query": {"type": "string"}, "limit": {"type": "integer", "minimum": 1, "maximum": 1000}}), fn=lambda a, au: tool_list_theorems(a), ro=True),
    dict(name="lean_verify_proof", title="Verify a proof", description="Check a proof with the live Lean toolchain. Public: {module, theorem?} re-imports a shipped module and prints each theorem's axiom dependencies (only propext/Classical.choice/Quot.sound is accepted). With a bearer token: {source} elaborates and kernel-checks an arbitrary Lean 4 file (core only, no Mathlib), rejecting sorry.",
         inputSchema=obj({"module": {"type": "string"}, "theorem": {"type": "string"}, "source": {"type": "string", "description": "Lean 4 source (bearer token required)"}, "timeout_s": {"type": "integer", "maximum": 120}}), fn=lambda a, au: tool_verify_proof(a, au), ro=True),
    dict(name="lean_execute_sbpf", title="Execute sBPF in Lean semantics", description="Run a straight-line sBPF program (hex bytes: lddw, mov64, ALU64 add/sub/mul/div/mod, exit) in the Lean sBPF semantics and return r0-r9 or the fault. Anything outside the modelled subset is rejected, not guessed.",
         inputSchema=obj({"program_hex": {"type": "string", "description": "8-byte-aligned instruction bytes in hex"}}, ["program_hex"]), fn=lambda a, au: tool_execute_sbpf(a), ro=True),
    dict(name="lean_compare_agave", title="Differential test vs solana-sbpf (Agave's VM)", description="Run the Lean-vs-solana-sbpf-0.13.1 differential oracle live: generated ALU64 streams (or one custom program_hex) are executed in both and compared register-for-register. Returns the equivalence table and any minimized divergence.",
         inputSchema=obj({"cases_per_family": {"type": "integer", "minimum": 1, "maximum": 2000}, "seed": {"type": "integer"}, "program_hex": {"type": "string"}}), fn=lambda a, au: tool_compare_agave(a), ro=True),
    dict(name="lean_vote_proof", title="Voting-rule conformance vectors", description="Run the lsc-compiled vote encoder / tower fork-choice / vote-account init / switch test binaries and return their PASS/FAIL output. Expected bytes come from Agave's own Rust crates and hand-built bincode. Byte-exact vectors, not a safety proof.",
         inputSchema=obj({"suite": {"type": "string", "enum": ["all", "vote", "tower", "init", "switch"]}}), fn=lambda a, au: tool_vote_proof(a), ro=True),
    dict(name="lean_benchmarks", title="Live performance comparison", description="Run short live benchmarks on this machine: lsc (pure Lean) SHA-256 / SHA-512 / ed25519 verify+sign vs openssl and libsodium bindings, same host, same run. Noisy on a shared vCPU; caveats included.",
         inputSchema=obj({"suite": {"type": "string", "enum": ["crypto"]}}), fn=lambda a, au: tool_benchmarks(a), ro=True),
    dict(name="lean_fleet_status", title="Lean fleet status", description="Read-only status of the whole Lean Fly fleet (validator, gossip, prover, proofs service, this MCP, the lean.clawdcompute.us front end): running machines via Fly .internal DNS plus each app's status sidecar over 6PN where one exists. Never wakes a stopped app; unreachable services are reported as unreachable, not guessed.",
         inputSchema=obj({}), fn=lambda a, au: tool_fleet_status(a), ro=True),
    dict(name="lean_validator_status", title="Validator status", description="Read-only status of musebook-validator (the Lean mainnet vote stack) from its status sidecar over Fly 6PN: mode, vote-loop state, chain view (identity, vote account, cluster slot). Status only: this tool cannot start, stop or reconfigure the validator.",
         inputSchema=obj({}), fn=lambda a, au: tool_peer_status("musebook-validator")(a), ro=True),
    dict(name="lean_gossip_status", title="Gossip status", description="Read-only status of musebook-gossip (the Solana gossip capture node) from its status sidecar over Fly 6PN: capture state, peers, packet/pull counters and milestones.",
         inputSchema=obj({}), fn=lambda a, au: tool_peer_status("musebook-gossip")(a), ro=True),
    dict(name="lean_prover_status", title="Prover status", description="Read-only status of musebook-prover (DeepSeek-Prover-V2-7B proving API): whether a machine is currently running, from Fly .internal DNS. The prover auto-stops when idle and this check never wakes it; its API listens on IPv4 only, so HTTP health is not verifiable over 6PN and is reported as such.",
         inputSchema=obj({}), fn=lambda a, au: tool_peer_status("musebook-prover")(a), ro=True),
    dict(name="lean_proofs_status", title="Proofs service status", description="Read-only status of solanaos-lean-proofs (the solanaOS-lean proofs service): running machines via Fly .internal DNS plus a probe of the conventional /healthz path over 6PN. The app documents no status endpoint, so anything beyond that is reported as not exposed.",
         inputSchema=obj({}), fn=lambda a, au: tool_peer_status("solanaos-lean-proofs")(a), ro=True),
]
TBY = {t["name"]: t for t in TOOLS}

def public_tool(t):
    return dict(name=t["name"], title=t["title"], description=t["description"], inputSchema=t["inputSchema"], annotations=dict(readOnlyHint=True, openWorldHint=False, idempotentHint=True, destructiveHint=False))

def rpc_ok(i, r): return {"jsonrpc": "2.0", "id": i, "result": r}
def rpc_err(i, c, m): return {"jsonrpc": "2.0", "id": i, "error": {"code": c, "message": m}}

def handle_rpc(msg, authed):
    if not isinstance(msg, dict) or msg.get("jsonrpc") != "2.0":
        return rpc_err(None, -32600, "Invalid Request")
    m, i, p = msg.get("method"), msg.get("id"), msg.get("params") or {}
    if m is None:
        return None  # a response from the client; nothing to do
    if i is None:
        return None  # notification
    if m == "initialize":
        pv = p.get("protocolVersion")
        return rpc_ok(i, dict(protocolVersion=pv if pv in SUPPORTED else PROTOCOL, capabilities={"tools": {"listChanged": False}},
                              serverInfo=dict(name="lean-solana-client-mcp", title="Lean Solana Client MCP", version="1.0.0"),
                              instructions="Tools backed by real commands: Lean toolchain, the sBPF oracle, solana-sbpf reference, lsc vote vectors, live crypto benchmarks. Unavailable pieces return an explicit error."))
    if m == "ping": return rpc_ok(i, {})
    if m == "tools/list": return rpc_ok(i, {"tools": [public_tool(t) for t in TOOLS]})
    if m == "tools/call":
        t = TBY.get(p.get("name"))
        if not t: return rpc_err(i, -32602, f"Unknown tool: {p.get('name')}")
        args = p.get("arguments") or {}
        if not isinstance(args, dict): return rpc_err(i, -32602, "arguments must be an object")
        try:
            res = t["fn"](args, authed)
            return rpc_ok(i, {"content": [{"type": "text", "text": json.dumps(res, indent=2, default=str)}], "structuredContent": res if isinstance(res, dict) else {"result": res}, "isError": False})
        except ToolError as e:
            return rpc_ok(i, {"content": [{"type": "text", "text": f"error: {e}"}], "isError": True})
        except (ValueError, TypeError) as e:
            return rpc_ok(i, {"content": [{"type": "text", "text": f"error: bad arguments: {e}"}], "isError": True})
        except Exception as e:
            return rpc_ok(i, {"content": [{"type": "text", "text": f"error: internal failure in {t['name']}: {type(e).__name__}: {str(e)[:200]}"}], "isError": True})
    if m in ("resources/list", "prompts/list"):
        return rpc_ok(i, {"resources" if m.startswith("res") else "prompts": []})
    return rpc_err(i, -32601, f"Method not found: {m}")

DASH = """<!doctype html><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1"><title>Lean Solana client</title>
<style>body{font:15px/1.5 ui-sans-serif,system-ui;background:#0e0b16;color:#e9e6f2;max-width:920px;margin:2rem auto;padding:0 1rem}h1{font-weight:500}code,pre{font:13px ui-monospace,monospace;background:#1a1526;padding:.1rem .3rem;border-radius:4px}pre{padding:.8rem;overflow:auto}a{color:#14f195}table{border-collapse:collapse}td,th{padding:.25rem .8rem;border-bottom:1px solid #2b2540;text-align:left}.ok{color:#14f195}.bad{color:#ff6b6b}</style>
<h1>Lean Solana client</h1><p>Live from the running service. MCP endpoint: <code>POST /mcp</code> (streamable HTTP). Nothing on this page is hardcoded.</p>
%s"""

def dashboard():
    st = tool_status({}); th = tool_list_theorems({"limit": 1})
    rows = "".join(f"<tr><td>{html.escape(a)}</td><td class={'ok' if d['resolves'] else 'bad'}>{'running (resolves on 6PN)' if d['resolves'] else 'not running'}</td></tr>" for a, d in st["peers"].items())
    pm = "".join(f"<tr><td>{html.escape(k)}</td><td>{v}</td></tr>" for k, v in th["per_module"].items())
    body = f"<h2>Service</h2><p>{html.escape(st['toolchain'])} · up {st['uptime_s']}s · build <code>{html.escape(json.dumps(st['build']))}</code></p>"
    body += f"<h2>Fly apps (private network)</h2><table>{rows}</table>"
    body += f"<h2>Theorems: {th['total_theorems']}</h2><table><tr><th>module</th><th>theorems</th></tr>{pm}</table>"
    body += "<h2>Tools</h2><table>" + "".join(f"<tr><td><code>{t['name']}</code></td><td>{html.escape(t['description'][:140])}…</td></tr>" for t in TOOLS) + "</table>"
    body += "<p>Static PoC pages: <a href=/poc/>/poc/</a></p>"
    return (DASH % body).encode()

class H(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "lean-mcp"
    def log_message(self, f, *a): sys.stderr.write("%s %s\n" % (self.address_string(), f % a))
    def _send(self, code, body=b"", ctype="application/json", extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype); self.send_header("Content-Length", str(len(body)))
        self.send_header("Access-Control-Allow-Origin", "*"); self.send_header("Access-Control-Allow-Headers", "content-type, authorization, mcp-session-id, mcp-protocol-version, accept")
        self.send_header("Access-Control-Expose-Headers", "mcp-session-id"); self.send_header("Access-Control-Allow-Methods", "GET, POST, DELETE, OPTIONS")
        for k, v in (extra or {}).items(): self.send_header(k, v)
        self.end_headers()
        if self.command != "HEAD": self.wfile.write(body)
    def authed(self):
        a = self.headers.get("Authorization", "")
        return bool(TOKEN) and a.startswith("Bearer ") and hashlib.sha256(a[7:].encode()).digest() == hashlib.sha256(TOKEN.encode()).digest()
    def do_OPTIONS(self): self._send(204)
    def do_DELETE(self): self._send(200 if self.path.split("?")[0] == "/mcp" else 404)
    def do_HEAD(self): self.do_GET()
    def do_GET(self):
        p = self.path.split("?")[0]
        if p == "/healthz": return self._send(200, b'{"ok":true}')
        if p == "/mcp": return self._send(405, b'{"error":"This server answers POST only (no server-initiated SSE stream)."}', extra={"Allow": "POST, DELETE, OPTIONS"})
        if p == "/status.json":
            try: return self._send(200, json.dumps(tool_status({}), default=str).encode())
            except Exception as e: return self._send(500, json.dumps({"error": str(e)}).encode())
        if p in ("/", "/index.html"):
            try: return self._send(200, dashboard(), "text/html; charset=utf-8")
            except Exception as e: return self._send(500, f"dashboard error: {e}".encode(), "text/plain")
        if p == "/poc" : return self._send(301, b"", extra={"Location": "/poc/"})
        if p.startswith("/poc/"):
            rel = p[5:] or "index.html"
            root = os.path.realpath(os.environ.get("POC_WEB", "/opt/lean/pocweb"))
            fp = os.path.realpath(os.path.join(root, rel))
            if os.path.isdir(fp): fp = os.path.join(fp, "index.html")
            if fp.startswith(root) and os.path.isfile(fp):
                ct = {"html": "text/html; charset=utf-8", "js": "text/javascript", "css": "text/css", "svg": "image/svg+xml", "json": "application/json", "png": "image/png"}.get(fp.rsplit(".", 1)[-1], "application/octet-stream")
                return self._send(200, open(fp, "rb").read(), ct)
        self._send(404, b'{"error":"not found"}')
    def do_POST(self):
        if self.path.split("?")[0] != "/mcp": return self._send(404, b'{"error":"not found"}')
        try: n = int(self.headers.get("Content-Length", "0"))
        except ValueError: n = 0
        if n <= 0 or n > 200000: return self._send(400, json.dumps(rpc_err(None, -32600, "bad or oversized body")).encode())
        try: msg = json.loads(self.rfile.read(n))
        except Exception: return self._send(400, json.dumps(rpc_err(None, -32700, "Parse error")).encode())
        au = self.authed()
        extra = {}
        if isinstance(msg, dict) and msg.get("method") == "initialize": extra["Mcp-Session-Id"] = uuid.uuid4().hex
        if isinstance(msg, list):
            outs = [r for r in (handle_rpc(m, au) for m in msg) if r is not None]
            return self._send(200 if outs else 202, json.dumps(outs).encode() if outs else b"", extra=extra)
        resp = handle_rpc(msg, au)
        if resp is None: return self._send(202, b"")
        self._send(200, json.dumps(resp, default=str).encode(), extra=extra)

class Srv(ThreadingHTTPServer):
    address_family = socket.AF_INET6
    daemon_threads = True
    def server_bind(self):
        self.socket.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 0)
        super().server_bind()

if __name__ == "__main__":
    print(f"lean-mcp listening on [::]:{PORT} (token auth for source verification: {'enabled' if TOKEN else 'DISABLED'})", flush=True)
    Srv(("::", PORT), H).serve_forever()
