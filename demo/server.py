#!/usr/bin/env python3
"""lean-solana-client live demo server (stdlib only).

Runs the real lsc-compiled static binaries (out/live_ring, out/live_crypto) and the reference
baselines (C ring, openssl, libsodium) in a time-sliced rotation, parses their stdout batch by
batch and streams the results to the dashboard over Server-Sent Events. Nothing is hardcoded:
every number on the page is computed from a line some process printed during this session.

Two lanes run concurrently: the ring lane (CPUs RING_A/RING_B) and the crypto lane (CPU CRYPTO).
Within a lane, one workload runs at a time; lsc and its baselines alternate in the same lane.
"""
import argparse, bisect, collections, json, math, os, platform, queue, re, signal, socket
import secrets, struct, subprocess, sys, threading, time, urllib.parse, urllib.request
import http.client
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OUT = os.path.join(ROOT, "out")
sys.path.insert(0, HERE)
import edrecord  # noqa: E402
import ogcard  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("--host", default=os.environ.get("HOST", "127.0.0.1"))
ap.add_argument("--port", type=int, default=int(os.environ.get("PORT", "8787")))
ap.add_argument("--cloud", action="store_true", default=os.environ.get("DEMO_CLOUD") == "1",
                help="shared-cloud banner + public-safety limits")
ap.add_argument("--max-viewers", type=int, default=int(os.environ.get("DEMO_MAX_VIEWERS", "40")))
ap.add_argument("--bin", default=os.environ.get("DEMO_BIN", ""), help="directory with live_ring/live_crypto/ring_live_c")
ap.add_argument("--slice", type=float, default=1.6, help="seconds per workload slice")
ap.add_argument("--ring-cpus", default="2,4")
ap.add_argument("--crypto-cpu", type=int, default=6)
ap.add_argument("--serial", action="store_true", help="one lane at a time (no concurrency)")
ap.add_argument("--always", action="store_true", help="keep benchmarking with no viewer")
ap.add_argument("--no-gossip", action="store_true", default=os.environ.get("DEMO_GOSSIP") == "off",
                help="do not run the live gossip client (out/gossip)")
ap.add_argument("--gossip-dur", type=int, default=int(os.environ.get("DEMO_GOSSIP_DUR", "86400")),
                help="seconds per gossip run before the supervisor restarts it")
ap.add_argument("--gossip-cluster", default=os.environ.get("DEMO_GOSSIP_CLUSTER", "mainnet"),
                choices=("mainnet", "devnet"))
ap.add_argument("--gossip-advertise", default=os.environ.get("DEMO_GOSSIP_ADVERTISE"),
                help="public IPv4:port to advertise (the client binds the same UDP port)")
args = ap.parse_args()
if args.bin:
    OUT = os.path.abspath(args.bin)
AFF = sorted(os.sched_getaffinity(0))
RA, RB = map(int, args.ring_cpus.split(","))
CC = args.crypto_cpu
if not {RA, RB, CC} <= set(AFF):          # e.g. a small cloud container: use what we are given
    RA, RB = (AFF[0], AFF[1]) if len(AFF) >= 2 else (AFF[0], AFF[0])
    CC = AFF[2] if len(AFF) >= 3 else AFF[0]
    if len(AFF) < 3:
        args.serial = True
with open("/proc/cpuinfo") as _f:
    _FLAGS = next((l for l in _f if l.startswith("flags")), "")
HAVE_AVX2 = " avx2" in _FLAGS

def have(mod):
    try:
        __import__(mod); return True
    except ImportError:
        return False
HAVE_NACL, HAVE_CRYPTO = have("nacl"), have("cryptography")

# ── workloads ─────────────────────────────────────────────────────────────────
# ring: kind 0 pingpong / 1 stream; (spin, fx): busy (0,0) futex (0,1) hybrid (4096,1)
MODES = {"busy": (0, 0), "futex": (0, 1), "hybrid": (4096, 1)}
PP_N = {"busy": 150000, "futex": 3000, "hybrid": 150000}       # ≈20-100 ms batches (futex small: slow on shared vCPUs)
ST_N = {"busy": 4000000, "futex": 300000, "hybrid": 700000}
BIG = 1 << 40
W = []

def ring_lsc(kind, mode, n):
    spin, fx = MODES[mode]
    return [os.path.join(OUT, "live_ring")], struct.pack("<7Q", kind, spin, fx, n, BIG, RA, RB)

def ring_c(kind, mode, n, cached):
    spin, fx = MODES[mode]
    return [os.path.join(OUT, "ring_live_c"), str(kind), str(spin), str(fx), str(n), str(BIG),
            str(RA), str(RB), str(cached)], b""

for test, kind, NN in (("pingpong", 0, PP_N), ("stream", 1, ST_N)):
    for mode in MODES:
        W.append(dict(id=f"{test}-{mode}-lsc", lane="ring", test=test, mode=mode, impl="lsc",
                      label="lsc (pure Lean)", cmd=ring_lsc(kind, mode, NN[mode])))
        W.append(dict(id=f"{test}-{mode}-c", lane="ring", test=test, mode=mode, impl="c",
                      label="C -O2 (no cached idx)", cmd=ring_c(kind, mode, NN[mode], 0)))
        if mode == "busy":
            W.append(dict(id=f"{test}-{mode}-ccached", lane="ring", test=test, mode=mode, impl="ccached",
                          label="C -O2 + cached idx", cmd=ring_c(kind, mode, NN[mode], 1)))

def crypto_lsc(kind, ln, reps, rec=b""):
    cfg = struct.pack("<8Q", kind, ln, reps, BIG, CC, 0, 0, 0)
    return [os.path.join(OUT, "live_crypto")], cfg + rec

def base(kind, ln, reps):
    return [sys.executable, os.path.join(HERE, "baselines.py"), kind, str(ln), str(reps), str(BIG), str(CC)], b""

REC = edrecord.record()
MiB = 1 << 20
CRYPTO = [
    ("sha256", "lsc", "lsc scalar", crypto_lsc(5, MiB, 12)),
    ("sha256", "lscni", "lsc SHA-NI", crypto_lsc(6, MiB, 12)),
    ("sha256", "lscx8", "lsc AVX2 8-way", crypto_lsc(1, 256 * 1024, 16) if HAVE_AVX2 else None),
    ("sha256", "openssl", "openssl (hashlib)", base("sha256-openssl", MiB, 150)),
    ("sha512", "lsc", "lsc scalar", crypto_lsc(2, MiB, 16)),
    ("sha512", "openssl", "openssl (hashlib)", base("sha512-openssl", MiB, 80)),
    ("edverify", "lsc", "lsc", crypto_lsc(3, 0, 300, REC)),
    ("edverify", "openssl", "openssl (pyca)", base("ed-verify-openssl", 0, 1100) if HAVE_CRYPTO else None),
    ("edverify", "sodium", "libsodium (PyNaCl)", base("ed-verify-sodium", 0, 2200) if HAVE_NACL else None),
    ("edsign", "lsc", "lsc", crypto_lsc(4, 0, 250, REC)),
    ("edsign", "openssl", "openssl (pyca)", base("ed-sign-openssl", 0, 3000) if HAVE_CRYPTO else None),
    ("edsign", "sodium", "libsodium (PyNaCl)", base("ed-sign-sodium", 0, 5000) if HAVE_NACL else None),
]
for test, impl, label, cmd in CRYPTO:
    if cmd:
        W.append(dict(id=f"{test}-{impl}", lane="crypto", test=test, mode="", impl=impl, label=label, cmd=cmd))
WBY = {w["id"]: w for w in W}

# expected outputs (reference digests / signature) for the correctness badges
import hashlib  # noqa: E402
EXPECT = {
    "sha256-lsc": hashlib.sha256(b"\x5a" * MiB).hexdigest(),
    "sha256-lscni": hashlib.sha256(b"\x5a" * MiB).hexdigest(),
    "sha256-lscx8": hashlib.sha256(b"\x5a" * 256 * 1024).hexdigest(),
    "sha256-openssl": hashlib.sha256(b"\x5a" * MiB).hexdigest(),
    "sha512-lsc": hashlib.sha512(b"\x5a" * MiB).hexdigest(),
    "sha512-openssl": hashlib.sha512(b"\x5a" * MiB).hexdigest(),
}
REFSIG = REC[72:136].hex()
for k in ("edsign-lsc", "edsign-openssl", "edsign-sodium"):
    EXPECT[k] = REFSIG

# ── histogram helpers ────────────────────────────────────────────────────────
FB = 262143                                    # overflow bucket of the fine TSC histogram (live_ring / ring_live_c)
LO, HI, NBINS = 100.0, 200000.0, 180           # log bins in ns for the chart
EDGES = [LO * (HI / LO) ** (i / NBINS) for i in range(NBINS + 1)]

def pctl(hist_items, total, q):
    """hist_items: sorted [(ticks, count)]; exact percentile in ticks"""
    target = math.ceil(total * q)
    acc = 0
    for t, c in hist_items:
        acc += c
        if acc >= target:
            return t
    return hist_items[-1][0] if hist_items else 0

# ── shared state ─────────────────────────────────────────────────────────────
lock = threading.Lock()
STATE = {w["id"]: dict(id=w["id"], batches=0, last=None, slice=None, hist=None, spark=[], ok=None,
                       err=None) for w in W}
RUNNING = {"ring": None, "crypto": None}
FOCUS = {"ring": None, "crypto": None}
SUBS = set()
ORDER = []          # SSE session tokens in connect order; ORDER[0] drives (focus control)
SUBQ = {}           # token -> queue (directed "you drive / you watch" messages)

def publish_driver():
    with lock:
        drv = ORDER[0] if ORDER else None
        n = len(ORDER)
        items = list(SUBQ.items())
    for tok, q in items:
        try:
            q.put_nowait(json.dumps(dict(type="driver", you=(tok == drv), viewers=n)))
        except queue.Full:
            pass
RAW = collections.deque(maxlen=40)
T0 = time.time()
viewers = threading.Event()

def publish(ev):
    data = json.dumps(ev, separators=(",", ":"))
    with lock:
        for q in list(SUBS):
            try:
                q.put_nowait(data)
            except queue.Full:
                pass

# ── gossip lane ──────────────────────────────────────────────────────────────
# Runs the real lsc gossip client (out/gossip, prog/gossip/gossip.lean) as a
# long-lived child: signed PullRequests to a mainnet entrypoint, every inbound
# CrdsValue signature verified by the repo's own ed25519. The supervisor only
# parses the binary's own status lines — counters are never synthesized here.
# If no gossip packets come back the snapshot says so (status "no-inbound")
# instead of faking flow — and the supervisor's UDP DNS control probe
# (udp_dns_probe) separates "this host's UDP is dead" from "the entrypoint's
# reachability gate dropped us", which look identical in the counters alone.
# On Railway the probe replies fine; the gate is Agave's verify_gossip_addr
# (advertised-address check + ping) — see PHASE3-GOSSIP.md, Nov 27 addendum.
GOSSIP_BIN = os.path.join(OUT, "gossip")
GOSSIP = dict(enabled=not args.no_gossip, status="disabled" if args.no_gossip else "starting",
              cluster=args.gossip_cluster, entrypoint=None, entrypoint_source=None,
              id=None, t_s=0, nodes=0, records=0, verified=0, bad=0, malformed=0,
              pkts=0, pongs=0, pulls=0, verified_per_s=0.0,
              cum_records=0, cum_verified=0, cum_bad=0, nodes_max=0,
              started_at=None, restarts=0, last_line=None, udp_probe=None)
GOSSIP_OFF = dict(records=0, verified=0, bad=0)   # folded in on each restart
_gossip_prev = {"wall": None, "verified": 0}
GOSSIP_STATUS_RE = re.compile(
    r"t=(\d+)s nodes=(\d+) records=(\d+) verified=(\d+) bad=(\d+) malformed=(\d+) "
    r"pkts=(\d+) pongs=(\d+) pulls=(\d+)")
GOSSIP_HEADER_RE = re.compile(r"gossip-client v1 cluster=(\S+) entrypoint=(\S+) bind-port=(\d+)")
ENTRYPOINT_HOST = {"mainnet": "entrypoint.mainnet-beta.solana.com",
                   "devnet": "entrypoint.devnet.solana.com"}

def gossip_snapshot():
    with lock:
        return dict(GOSSIP)

def _gossip_set(**kw):
    with lock:
        GOSSIP.update(kw)
    publish(dict(type="gossip", gossip=gossip_snapshot()))

def resolve_entrypoint_ip(host):
    """Fresh entrypoint A record over HTTPS (DoH) — the one lookup that works
    even where UDP DNS does not. None on failure: the binary then falls back
    to its own DNS, then to its compiled-in fallback constant."""
    try:
        req = urllib.request.Request(
            f"https://cloudflare-dns.com/dns-query?name={host}&type=A",
            headers={"Accept": "application/dns-json", "User-Agent": "lean-solana-demo"})
        with urllib.request.urlopen(req, timeout=6) as r:
            for a in json.load(r).get("Answer", []):
                if a.get("type") == 1:
                    return a["data"]
    except Exception:
        pass
    return None

def udp_dns_probe(host):
    """Network-layer control experiment, independent of gossip semantics:
    one raw DNS A query for the entrypoint host to 1.1.1.1:53 over UDP from
    an ephemeral port, up to 5 s for any reply. Proves (or refutes) that
    inbound UDP replies reach this host at all."""
    qname = b"".join(bytes([len(p)]) + p.encode() for p in host.split(".")) + b"\x00"
    pkt = struct.pack(">HHHHHH", 0x1EAF, 0x0100, 1, 0, 0, 0) + qname + struct.pack(">HH", 1, 1)
    t0 = time.time()
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.settimeout(5)
        s.sendto(pkt, ("1.1.1.1", 53))
        data, _ = s.recvfrom(2048)
        s.close()
        return dict(reply=True, bytes=len(data), ms=round((time.time() - t0) * 1000),
                    at=time.strftime("%H:%M:%S UTC", time.gmtime()))
    except Exception as e:
        return dict(reply=False, error=type(e).__name__,
                    ms=round((time.time() - t0) * 1000),
                    at=time.strftime("%H:%M:%S UTC", time.gmtime()))

def _gossip_parse(line):
    m = GOSSIP_HEADER_RE.search(line)
    if m:
        _gossip_set(entrypoint=m.group(2), status="starting", t_s=0, nodes=0, records=0,
                    verified=0, bad=0, malformed=0, pkts=0, pongs=0, pulls=0,
                    verified_per_s=0.0)
        return
    if line.startswith("entrypoint source:"):
        _gossip_set(entrypoint_source=line.split(":", 1)[1].strip())
        return
    if line.startswith("id="):
        _gossip_set(id=line[3:].strip())
        return
    m = GOSSIP_STATUS_RE.search(line)
    if not m:
        return
    t_s, nodes, records, verified, bad, malformed, pkts, pongs, pulls = map(int, m.groups())
    now = time.time()
    prev = _gossip_prev
    vps = GOSSIP["verified_per_s"]
    if prev["wall"] is not None and now > prev["wall"] and verified >= prev["verified"]:
        vps = (verified - prev["verified"]) / (now - prev["wall"])
    prev["wall"], prev["verified"] = now, verified
    status = "live" if pkts > 0 else ("no-inbound" if t_s >= 20 else "starting")
    with lock:
        RAW.append(f"[gossip] {line[:150]}")
    _gossip_set(status=status, t_s=t_s, nodes=nodes, records=records, verified=verified,
                bad=bad, malformed=malformed, pkts=pkts, pongs=pongs, pulls=pulls,
                verified_per_s=round(vps, 2),
                cum_records=GOSSIP_OFF["records"] + records,
                cum_verified=GOSSIP_OFF["verified"] + verified,
                cum_bad=GOSSIP_OFF["bad"] + bad,
                nodes_max=max(GOSSIP["nodes_max"], nodes), last_line=line)

def gossip_supervisor():
    if args.no_gossip:
        return
    if not os.path.exists(GOSSIP_BIN):
        _gossip_set(status="missing")
        print(f"gossip: {GOSSIP_BIN} not found, gossip lane disabled", flush=True)
        return
    backoff = 5
    while True:
        _gossip_set(udp_probe=udp_dns_probe(ENTRYPOINT_HOST[args.gossip_cluster]))
        ip = resolve_entrypoint_ip(ENTRYPOINT_HOST[args.gossip_cluster])
        argv = [GOSSIP_BIN]
        if args.gossip_cluster == "mainnet":
            argv.append("mainnet")
        argv.append(f"dur={args.gossip_dur}")
        if args.gossip_advertise:
            argv.append(f"advert={args.gossip_advertise}")
        if ip:
            argv.append(f"ip={ip}")
        _gossip_set(status="starting", started_at=time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime()),
                    entrypoint_source=f"doh (cloudflare) -> {ip}" if ip else "binary dns/fallback")
        try:
            p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 start_new_session=True, bufsize=0)
        except OSError as e:
            _gossip_set(status="exited", last_line=str(e))
            time.sleep(backoff)
            continue
        CUR["gossip"] = p
        try:
            for raw in iter(p.stdout.readline, b""):
                _gossip_parse(raw.decode(errors="replace").strip())
        finally:
            p.wait()
            with lock:
                GOSSIP_OFF["records"] += GOSSIP["records"]
                GOSSIP_OFF["verified"] += GOSSIP["verified"]
                GOSSIP_OFF["bad"] += GOSSIP["bad"]
                GOSSIP["restarts"] += 1
                GOSSIP["records"] = GOSSIP["verified"] = GOSSIP["bad"] = 0
            _gossip_prev["wall"] = None
            _gossip_set(status="exited")
        time.sleep(backoff)

def parse_pp(w, parts, agg):
    k, n, ns, ticks, bad, mx = map(int, parts[1:7])
    h = {}
    for tok in parts[7:]:
        a, b = tok.split(":")
        h[int(a)] = int(b)
    npt = ns / ticks
    items = sorted(h.items())
    agg["n"] += n; agg["ns"] += ns; agg["ticks"] += ticks; agg["bad"] += bad
    agg["max"] = max(agg["max"], mx)
    for t, c in items:
        agg["h"][t] += c
    m = dict(rtps=n * 1e9 / ns, p50=pctl(items, n, .5) * npt, p99=pctl(items, n, .99) * npt,
             p999=pctl(items, n, .999) * npt, max=mx * npt, bad=bad, n=n, ms=ns / 1e6)
    m["over"] = [q for q in ("p50", "p99", "p999") if pctl(items, n, {"p50": .5, "p99": .99, "p999": .999}[q]) >= FB]
    an = agg["n"]; anpt = agg["ns"] / agg["ticks"]
    aitems = sorted(agg["h"].items())
    sl = dict(rtps=an * 1e9 / agg["ns"], p50=pctl(aitems, an, .5) * anpt, p99=pctl(aitems, an, .99) * anpt,
              p999=pctl(aitems, an, .999) * anpt, max=agg["max"] * anpt, n=an, bad=agg["bad"])
    sl["over"] = [q for q, f in (("p50", .5), ("p99", .99), ("p999", .999)) if pctl(aitems, an, f) >= FB]
    bins = [0] * NBINS
    for t, c in aitems:
        v = t * anpt
        i = min(NBINS - 1, max(0, bisect.bisect_right(EDGES, v) - 1))
        bins[i] += c
    return m, sl, bins, agg["bad"] == 0

def parse_st(w, parts, agg):
    k, n, ns, ok = map(int, parts[1:5])
    agg["n"] += n; agg["ns"] += ns; agg["okall"] = agg.get("okall", True) and ok == 1
    m = dict(nspm=ns / n, mps=n * 1e9 / ns, n=n, ms=ns / 1e6, ok=ok)
    sl = dict(nspm=agg["ns"] / agg["n"], mps=agg["n"] * 1e9 / agg["ns"], n=agg["n"])
    return m, sl, None, agg["okall"]

def parse_cr(w, parts, agg):
    k, units, ns, okc = map(int, parts[1:5]); hx = parts[5] if len(parts) > 5 else "-"
    agg["n"] += units; agg["ns"] += ns
    isops = w["test"].startswith("ed")
    rate = units * 1e9 / ns / (1 if isops else 1e6)
    srate = agg["n"] * 1e9 / agg["ns"] / (1 if isops else 1e6)
    if w["test"] == "edverify":
        ok = okc == units
    else:
        ok = hx == EXPECT.get(w["id"])
    agg["okall"] = agg.get("okall", True) and ok
    m = dict(rate=rate, unit="ops/s" if isops else "MB/s", units=units, ms=ns / 1e6, out=hx[:16])
    return m, dict(rate=srate, n=agg["n"]), None, agg["okall"]

PARSERS = {"PP": parse_pp, "ST": parse_st, "CR": parse_cr}

def run_slice(w, dur):
    argv, stdin = w["cmd"]
    try:
        p = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             start_new_session=True, bufsize=0)
    except OSError as e:
        with lock:
            STATE[w["id"]]["err"] = str(e)
        return
    try:
        p.stdin.write(stdin); p.stdin.close()
    except BrokenPipeError:
        pass
    agg = dict(n=0, ns=0, ticks=0, bad=0, max=0, h=collections.Counter())
    CUR[w["lane"]] = p
    with lock:
        RUNNING[w["lane"]] = w["id"]
    publish(dict(type="running", lane=w["lane"], id=w["id"]))
    deadline = time.time() + dur
    timer = threading.Timer(dur + 0.05, lambda: _kill(p))
    timer.start()
    f = p.stdout
    try:
        for raw in iter(f.readline, b""):
            line = raw.decode(errors="replace").strip()
            parts = line.split()
            if not parts or parts[0] not in PARSERS:
                continue
            m, sl, bins, ok = PARSERS[parts[0]](w, parts, agg)
            st = STATE[w["id"]]
            with lock:
                st["batches"] += 1; st["last"] = m; st["slice"] = sl; st["ok"] = ok
                if bins is not None:
                    st["hist"] = bins
                RAW.append(f"[{w['id']}] {line[:150]}")
            publish(dict(type="batch", id=w["id"], last=m, slice=sl, hist=bins, ok=ok,
                         batches=st["batches"], raw=line[:150], t=time.time() - T0))
            if time.time() > deadline:
                break
    finally:
        timer.cancel(); _kill(p)
        try:
            err = p.stderr.read().decode(errors="replace")[-300:]
        except Exception:
            err = ""
        p.wait()
        st = STATE[w["id"]]
        with lock:
            if st["slice"]:
                key = {"pingpong": "p50", "stream": "nspm"}.get(w["test"], "rate")
                st["spark"] = (st["spark"] + [st["slice"][key]])[-40:]
            if agg["n"] == 0 and err:
                st["err"] = err
        publish(dict(type="slice_end", id=w["id"], spark=st["spark"]))

CUR = {}

def _kill_all(*_):
    for p in list(CUR.values()):
        _kill(p)

def _kill(p):
    if p.poll() is None:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

LANE_LOCK = threading.Lock()

def lane_loop(lane):
    ws = [w for w in W if w["lane"] == lane]
    i = 0
    while True:
        if not args.always and not viewers.is_set():
            with lock:
                RUNNING[lane] = None
            viewers.wait()
        f = FOCUS[lane]
        w = WBY[f] if f else ws[i % len(ws)]
        if not f:
            i += 1
        if args.serial:
            with LANE_LOCK:
                run_slice(w, args.slice)
        else:
            run_slice(w, args.slice)

def viewer_watch():
    while True:
        time.sleep(1)
        with lock:
            n = len(SUBS)
        if n:
            viewers.set()
        else:
            viewers.clear()

# ── machine/session metadata ─────────────────────────────────────────────────
def sh(cmd):
    try:
        return subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=5).stdout.strip()
    except Exception:
        return ""

def elf_info(path):
    try:
        with open(path, "rb") as f:
            b = f.read()
    except OSError:
        return None
    phoff, = struct.unpack_from("<Q", b, 0x20); phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
    interp = False; rwx = False
    for i in range(phnum):
        ptype, pflags = struct.unpack_from("<II", b, phoff + i * phentsize)
        if ptype == 3:
            interp = True
        if ptype == 1 and pflags & 7 == 7:
            rwx = True
    return dict(bytes=len(b), static=not interp, rwx=rwx)

# CPU features as detected by the lsc-compiled live_crypto binary itself (CPUID + XGETBV
# inside the Lean program, kind 7), decoded with the Cpu module's bit assignments.
FEAT_BITS = [(0, "AES-NI"), (1, "PCLMULQDQ"), (2, "AVX"), (3, "AVX2"), (4, "SHA-NI"),
             (5, "AVX512F"), (6, "AVX512DQ"), (7, "AVX512-IFMA"), (8, "AVX512BW"),
             (9, "AVX512VL"), (10, "VAES"), (11, "VPCLMULQDQ"), (12, "AVX512VBMI"),
             (13, "AVX512VBMI2"), (14, "AVX512VNNI"), (15, "AVX512BF16")]

def lsc_features():
    try:
        cfg = struct.pack("<8Q", 7, 0, 1, 1, CC, 0, 0, 0)
        out = subprocess.run([os.path.join(OUT, "live_crypto")], input=cfg,
                             capture_output=True, timeout=10).stdout.decode()
        for line in out.splitlines():
            p = line.split()
            # the CR line's second field is the batch index (0 for this one-shot
            # probe); the third field is the units slot, which kind 7 fills with
            # the feature mask.
            if len(p) >= 3 and p[0] == "CR":
                mask = int(p[2])
                names = [n for b, n in FEAT_BITS if mask >> b & 1]
                return mask, " + ".join(names) if names else "none"
    except Exception:
        pass
    return None, None

def meta():
    cpu = sh("grep -m1 'model name' /proc/cpuinfo | cut -d: -f2")
    feat_mask, feat_names = lsc_features()
    virt = sh("systemd-detect-virt 2>/dev/null") or sh("lscpu | grep -i 'hypervisor vendor' | cut -d: -f2")
    flags = sh("grep -m1 flags /proc/cpuinfo")
    return dict(
        host=socket.gethostname(), cpu=cpu, vcpus=os.cpu_count(), kernel=platform.release(), virt=virt or "none",
        avx2="avx2" in flags, sha_ni="sha_ni" in flags,
        simd_mask=feat_mask, simd=feat_names,
        commit=(os.environ.get("DEMO_COMMIT") or os.environ.get("RAILWAY_GIT_COMMIT_SHA", "")[:7]) or sh(f"git -C {ROOT} rev-parse --short HEAD"),
        dirty=False if (os.environ.get("DEMO_COMMIT") or os.environ.get("RAILWAY_GIT_COMMIT_SHA")) else bool(sh(f"git -C {ROOT} status --porcelain -- demo prog Lsc rt")),
        lean=sh(f"cat {ROOT}/lean-toolchain") or "leanprover/lean4:v4.36.0", gcc=sh("gcc --version | head -1"),
        openssl=sh("python3 -c 'import ssl;print(ssl.OPENSSL_VERSION)'"),
        sodium=sh("python3 -c 'import nacl;print(\"PyNaCl \"+nacl.__version__)'") or "not installed",
        started=time.strftime("%Y-%m-%d %H:%M:%S %Z", time.localtime(T0)),
        ring_cpus=[RA, RB], crypto_cpu=CC, affinity=AFF, cloud=args.cloud,
        cpu_mhz=sh("grep -m1 'cpu MHz' /proc/cpuinfo | cut -d: -f2").strip(),
        model_id=sh("grep -m1 -E '^model\\s' /proc/cpuinfo | cut -d: -f2").strip(), slice_s=args.slice, serial=args.serial,
        bins=EDGES,
        bins_note="exact per-round-trip TSC histogram, converted with the batch's measured ns/tick",
        elf={k: elf_info(os.path.join(OUT, k)) for k in ("live_ring", "live_crypto", "ring_live_c", "gossip")},
        workloads=[{k: w[k] for k in ("id", "lane", "test", "mode", "impl", "label")} for w in W],
        gossip=dict(enabled=not args.no_gossip, cluster=args.gossip_cluster),
        max_viewers=args.max_viewers,
        missing=([] if HAVE_NACL else ["libsodium rows (pip install pynacl)"]) +
                ([] if HAVE_CRYPTO else ["openssl ed25519 rows (pip install cryptography)"]) +
                ([] if os.path.exists(GOSSIP_BIN) else ["gossip binary (out/gossip)"]),
    )
META = meta()

# ── OG benchmark card ────────────────────────────────────────────────────────
def og_png(host):
    g = gossip_snapshot()
    with lock:
        st = {k: dict(v) for k, v in STATE.items()}
    cpu = (META["cpu"] or "").strip() or META["host"]
    cpu = cpu.replace(" 96-Core Processor", "").replace(" 128-Core Processor", "")
    date = time.strftime("%Y-%m-%d")
    if g.get("cum_verified", 0) > 0:
        headline = f"{g['cum_verified']:,}"
        label = f"gossip signatures verified - mainnet - bad {g.get('cum_bad', 0)}"
        lines = [f"at {g.get('verified_per_s', 0):,.0f} verified/s now - nodes seen {g.get('nodes_max', 0)}",
                 f"records {g.get('cum_records', 0):,} - every one checked by the repo own ed25519",
                 f"{cpu} - commit {META['commit']} - {date}"]
    else:
        ev = (st.get("edverify-lsc") or {}).get("slice") or {}
        so = (st.get("edverify-sodium") or {}).get("slice") or {}
        if ev.get("rate"):
            headline = f"{ev['rate']:,.0f}/s"
            label = "ed25519 verifies per second - pure Lean (lsc)"
            lines = [(f"libsodium {so['rate']:,.0f}/s in the same session" if so.get("rate")
                      else "openssl + libsodium baselines live in the same session"),
                     "futex IPC vs C - SHA-256/512 - mainnet gossip client",
                     f"{cpu} - commit {META['commit']} - {date}"]
        elif g.get("pulls", 0) > 0:
            headline = f"{g['pulls']:,}"
            label = "signed pull requests sent to mainnet"
            probe = g.get("udp_probe") or {}
            lines = ["0 packets back - the entrypoint reachability gate",
                     (f"udp control probe: reply {probe['bytes']} B in {probe['ms']} ms - network fine"
                      if probe.get("reply") else "gossip client running - see the live page for status"),
                     f"{cpu} - commit {META['commit']} - {date}"]
        else:
            headline = "LIVE"
            label = "real lsc binaries benchmarking now"
            lines = ["futex IPC - SHA-256/512 - ed25519 - mainnet gossip",
                     "every number printed by a process this session",
                     f"{cpu} - commit {META['commit']} - {date}"]
    return ogcard.render(headline, label, lines, host or "lean.clawdcompute.us")

def clip_path():
    for cand in (os.path.join(ROOT, "visuals", "live-demo.mp4"),
                 os.path.join(HERE, "web", "live-demo.mp4")):
        if os.path.exists(cand):
            return cand
    return None

# ── PoC apps (static front ends for the Lean PoCs in poc/web) ───────────────
POC_DIR = os.path.join(ROOT, "poc", "web")
POC_PAGES = {"": "index.html", "index": "index.html", "index.html": "index.html",
             "perps": "perps.html", "perps.html": "perps.html",
             "x402": "x402.html", "x402.html": "x402.html",
             "airdrop": "airdrop.html", "airdrop.html": "airdrop.html",
             "amm": "amm.html", "amm.html": "amm.html",
             "swap": "swap.html", "swap.html": "swap.html"}

def poc_file(path):
    """Map /poc, /poc/ and /poc/<name>[.html] to a file under poc/web, else None."""
    if path == "/poc" or path.startswith("/poc/"):
        fn = POC_PAGES.get(path[len("/poc"):].strip("/"))
        if fn:
            p = os.path.join(POC_DIR, fn)
            if os.path.exists(p):
                return p
    return None

# ── Console (/app) and same-origin upstream proxies ─────────────────────────
# The console page talks to three services through this origin, so the browser needs no CORS
# from them and the prover's SIWS challenge, which binds the upstream Host, stays valid:
#   /mcp        -> the Lean MCP server (streamable HTTP; JSON-RPC over POST)
#   /prover/... -> the Lean prover API (/healthz and /v1/* only)
#   /molt/...   -> molt.clawdcompute.us
# Requests are forwarded as-is (no body rewriting). Session cookies from upstream are dropped:
# the console uses the prover's session token as a Bearer header instead.
APP_FILE = os.path.join(HERE, "web", "app.html")
UPSTREAM = {
    "mcp": os.environ.get("LEAN_MCP_UPSTREAM", "https://lean-mcp.clawdcompute.us/mcp"),
    "prover": os.environ.get("PROVER_UPSTREAM", "https://prover.clawdcompute.us"),
    "molt": os.environ.get("MOLT_UPSTREAM", "https://molt.clawdcompute.us"),
}
PROXY_BODY_CAP = 2 * 1024 * 1024
PROXY_REQ_HEADERS = ("content-type", "accept", "authorization", "x-api-key", "mcp-session-id",
                     "mcp-protocol-version", "last-event-id")
PROXY_RESP_HEADERS = ("content-type", "mcp-session-id", "retry-after", "cache-control")
CORS_HEADERS = (("Access-Control-Allow-Origin", "*"),
                ("Access-Control-Allow-Headers", "content-type, authorization, accept, mcp-session-id, "
                                                 "mcp-protocol-version, last-event-id"),
                ("Access-Control-Expose-Headers", "mcp-session-id"),
                ("Access-Control-Allow-Methods", "GET, POST, DELETE, OPTIONS"))

def proxy_target(raw_path):
    """(service, absolute upstream URL) for a proxied path, else None."""
    u = urllib.parse.urlsplit(raw_path)
    path, q = u.path, ("?" + u.query if u.query else "")
    if ".." in path:
        return None
    if path in ("/mcp", "/mcp/"):
        return "mcp", UPSTREAM["mcp"] + q
    if path.startswith("/prover/"):
        rest = path[len("/prover"):]
        if rest == "/healthz" or rest.startswith("/v1/"):
            return "prover", UPSTREAM["prover"].rstrip("/") + rest + q
        return None
    if path == "/molt" or path.startswith("/molt/"):
        return "molt", UPSTREAM["molt"].rstrip("/") + (path[len("/molt"):] or "/") + q
    return None

def app_path(raw_path):
    return urllib.parse.urlsplit(raw_path).path in ("/app", "/app/", "/app.html", "/console")

# ── HTTP ─────────────────────────────────────────────────────────────────────
class H(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    def log_message(self, *a):
        pass
    def _send(self, code, body, ctype="application/json"):
        if isinstance(body, str):
            body = body.encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype); self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store"); self.end_headers(); self.wfile.write(body)
    def _proxy(self, method):
        tgt = proxy_target(self.path)
        if not tgt:
            return self._send(404, json.dumps({"error": "not a proxied path"}))
        svc, url = tgt
        n = int(self.headers.get("Content-Length") or 0)
        if n > PROXY_BODY_CAP:
            return self._send(413, json.dumps({"error": "request body too large"}))
        body = self.rfile.read(n) if n else None
        u = urllib.parse.urlsplit(url)
        hdrs = {k: self.headers[k] for k in PROXY_REQ_HEADERS if self.headers.get(k)}
        hdrs["X-Forwarded-For"] = self.client_address[0]
        hdrs["User-Agent"] = "lean-solana-client-console/1"
        Conn = http.client.HTTPSConnection if u.scheme == "https" else http.client.HTTPConnection
        conn = Conn(u.hostname, u.port, timeout=900 if svc == "prover" else 60)
        try:
            conn.request(method, (u.path or "/") + ("?" + u.query if u.query else ""), body=body, headers=hdrs)
            r = conn.getresponse()
        except (OSError, http.client.HTTPException) as e:
            conn.close()
            return self._send(502, json.dumps({"error": f"{svc} upstream unreachable: {type(e).__name__}: {e}",
                                               "upstream": f"{u.scheme}://{u.netloc}"}))
        try:
            self.send_response(r.status)
            for k in PROXY_RESP_HEADERS:
                if r.getheader(k):
                    self.send_header(k, r.getheader(k))
            if svc == "mcp":
                for k, v in CORS_HEADERS:
                    self.send_header(k, v)
            length = r.getheader("Content-Length")
            if length is not None and method != "HEAD":
                self.send_header("Content-Length", length); self.end_headers()
                self.wfile.write(r.read())
                return
            # streamed (NDJSON / SSE): pass chunks through as they arrive, then close
            self.send_header("Connection", "close"); self.end_headers(); self.close_connection = True
            while method != "HEAD":
                chunk = r.read1(65536)
                if not chunk:
                    break
                self.wfile.write(chunk); self.wfile.flush()
        except (BrokenPipeError, ConnectionResetError):
            pass
        finally:
            conn.close()
    def do_OPTIONS(self):
        if proxy_target(self.path) and proxy_target(self.path)[0] == "mcp":
            self.send_response(204)
            for k, v in CORS_HEADERS:
                self.send_header(k, v)
            self.send_header("Content-Length", "0"); self.end_headers()
            return
        self.send_response(204); self.send_header("Content-Length", "0"); self.end_headers()
    def do_DELETE(self):
        return self._proxy("DELETE")
    def do_GET(self):
        if proxy_target(self.path):
            return self._proxy("GET")
        if app_path(self.path):
            with open(APP_FILE, "rb") as f:
                return self._send(200, f.read(), "text/html; charset=utf-8")
        if self.path in ("/", "/index.html"):
            with open(os.path.join(HERE, "web", "index.html"), "rb") as f:
                return self._send(200, f.read(), "text/html; charset=utf-8")
        if self.path == "/favicon.ico":
            return self._send(204, b"", "image/x-icon")
        if self.path == "/api/meta":
            return self._send(200, json.dumps(META))
        if self.path == "/api/gossip":
            return self._send(200, json.dumps(gossip_snapshot()))
        if self.path == "/og.png":
            body = og_png(self.headers.get("Host", ""))
            self.send_response(200)
            self.send_header("Content-Type", "image/png"); self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "public, max-age=300"); self.end_headers()
            return self.wfile.write(body)
        if self.path == "/live-demo.mp4":
            p = clip_path()
            if not p:
                return self._send(404, "{}")
            with open(p, "rb") as f:
                body = f.read()
            self.send_response(200)
            self.send_header("Content-Type", "video/mp4"); self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "public, max-age=3600"); self.end_headers()
            return self.wfile.write(body)
        if self.path == "/api/state":
            with lock:
                return self._send(200, json.dumps(dict(state=STATE, running=RUNNING, focus=FOCUS,
                                                       gossip=dict(GOSSIP),
                                                       raw=list(RAW), t=time.time() - T0)))
        if self.path == "/events":
            q = queue.Queue(maxsize=2000)
            with lock:
                if len(SUBS) >= args.max_viewers:
                    return self._send(503, json.dumps({"error": "viewer limit reached, try again soon"}))
                SUBS.add(q)
                sid = secrets.token_hex(16); ORDER.append(sid); SUBQ[sid] = q
            viewers.set()
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream"); self.send_header("Cache-Control", "no-store")
            self.send_header("Connection", "keep-alive"); self.end_headers()
            try:
                hello = json.dumps(dict(type="hello", sid=sid))
                self.wfile.write(b"data: " + hello.encode() + b"\n\n"); self.wfile.flush()
                publish_driver()
                while True:
                    try:
                        d = q.get(timeout=10)
                        self.wfile.write(b"data: " + d.encode() + b"\n\n")
                    except queue.Empty:
                        self.wfile.write(b": ping\n\n")
                    self.wfile.flush()
            except (BrokenPipeError, ConnectionResetError, OSError):
                pass
            finally:
                with lock:
                    SUBS.discard(q)
                    if sid in ORDER:
                        ORDER.remove(sid)
                    SUBQ.pop(sid, None)
                publish_driver()
            return
        pf = poc_file(self.path)
        if pf:
            with open(pf, "rb") as f:
                return self._send(200, f.read(), "text/html; charset=utf-8")
        self._send(404, "{}")
    def do_HEAD(self):
        if self.path in ("/", "/index.html"):
            n = os.path.getsize(os.path.join(HERE, "web", "index.html"))
            ctype = "text/html; charset=utf-8"
        elif self.path == "/og.png":
            n = len(og_png(self.headers.get("Host", "")))
            ctype = "image/png"
        elif self.path == "/live-demo.mp4" and clip_path():
            n = os.path.getsize(clip_path())
            ctype = "video/mp4"
        elif app_path(self.path):
            n = os.path.getsize(APP_FILE)
            ctype = "text/html; charset=utf-8"
        elif poc_file(self.path):
            n = os.path.getsize(poc_file(self.path))
            ctype = "text/html; charset=utf-8"
        else:
            self.send_response(404); self.send_header("Content-Length", "0"); self.end_headers()
            return
        self.send_response(200)
        self.send_header("Content-Type", ctype); self.send_header("Content-Length", str(n))
        self.send_header("Cache-Control", "no-store"); self.end_headers()
    def do_POST(self):
        if proxy_target(self.path):
            return self._proxy("POST")
        if self.path.startswith("/api/focus"):
            n = int(self.headers.get("Content-Length") or 0)
            body = json.loads(self.rfile.read(min(n, 4096)) or b"{}")
            with lock:
                driver = ORDER[0] if ORDER else None
            if body.get("sid") != driver:
                return self._send(403, json.dumps({"error": "only the driving tab can pin workloads"}))
            wid = body.get("id")
            if wid in WBY:
                lane = WBY[wid]["lane"]
                FOCUS[lane] = None if FOCUS[lane] == wid else wid
            elif body.get("lane") in FOCUS:
                FOCUS[body["lane"]] = None
            publish(dict(type="focus", focus=FOCUS))
            return self._send(200, json.dumps(FOCUS))
        self._send(404, "{}")

def main():
    for w in W:
        exe = w["cmd"][0][0]
        if not os.path.exists(exe):
            sys.exit(f"missing {exe}: run ./demo/run.sh (it builds everything)")
    threading.Thread(target=viewer_watch, daemon=True).start()
    threading.Thread(target=gossip_supervisor, daemon=True).start()
    lanes = ["ring", "crypto"]
    for lane in lanes:
        threading.Thread(target=lane_loop, args=(lane,), daemon=True).start()
    srv = ThreadingHTTPServer((args.host, args.port), H)
    srv.daemon_threads = True
    print(f"cpus={AFF} ring={RA},{RB} crypto={CC} serial={args.serial} avx2={HAVE_AVX2} cloud={args.cloud}", flush=True)
    print(f"lean-solana-client live demo: http://{args.host}:{args.port}/  (Ctrl-C to stop)", flush=True)
    signal.signal(signal.SIGTERM, lambda *a: (_kill_all(), os._exit(0)))
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        _kill_all()

if __name__ == "__main__":
    main()
