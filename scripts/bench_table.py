#!/usr/bin/env python3
"""bench_table.py — helper for bench.sh: measures the same-machine baselines and prints the
one paste-ready markdown table. Baselines are measured HERE, in this run, on this machine:
  - SHA-256/512 + libsodium ed25519 via the repo's own demo/baselines.py (hashlib / PyNaCl)
  - AES-128-GCM, X25519, openssl ed25519 via `openssl speed`, the way scripts/bench_p2.py does
  - IPC C rows come from demo/c/ring_live.c output files produced by bench.sh
A baseline that is missing or fails is reported as "not available", never invented.
Inputs (files in $BENCH_TMP, written by bench.sh): lsc_sha.txt, lsc_x8.txt, lsc_ed.txt,
lsc_p2.txt, ipc_*.txt, suites.txt. Environment: BENCH_TMP, BENCH_REPS, BENCH_CPU_LABEL,
BENCH_COMMIT, BENCH_DATE."""
import os, re, statistics, subprocess, sys

T = os.environ.get("BENCH_TMP", "/tmp")
REPS = os.environ.get("BENCH_REPS", "3")
CPU = 2 if (os.cpu_count() or 1) >= 3 else 0


def read(name):
    p = os.path.join(T, name)
    return open(p).read() if os.path.exists(p) else ""


def med(xs):
    return statistics.median(xs) if xs else None


def floats(pattern, text, group=1):
    return [float(m.group(group)) for m in re.finditer(pattern, text)]


# ── lsc numbers (medians over the raw runs bench.sh collected) ──────────────────────────
sha = read("lsc_sha.txt")
lsc_sha256 = med(floats(r"sha256 64MiB MB/s=([\d.]+)", sha))
lsc_sha512 = med(floats(r"sha512 64MiB MB/s=([\d.]+)", sha))
x8 = read("lsc_x8.txt")
lsc_x8 = med(floats(r"sha256 AVX2 8-way MB/s=([\d.]+)", x8))
ed = read("lsc_ed.txt")
lsc_edv = med(floats(r"ed25519 verify/s=(\d+)", ed))
lsc_eds = med(floats(r"sign/s=(\d+)", ed))
p2 = read("lsc_p2.txt")
lsc_aes = med(floats(r"aes128gcm_seal_1200B_MBps=(\d+)", p2))
lsc_x25519 = med(floats(r"x25519_ops_per_s=(\d+)", p2))
lsc_hkdf = med(floats(r"hkdf_expand_label_per_s=(\d+)", p2))


# ── baselines measured in this run ──────────────────────────────────────────────────────
def baselines_py(kind, ln, reps, nb=3):
    """demo/baselines.py CR lines -> median rate (units/ns scaled by caller)."""
    try:
        out = subprocess.run(
            [sys.executable, "demo/baselines.py", kind, str(ln), str(reps), str(nb), str(CPU)],
            capture_output=True, text=True, timeout=600).stdout
    except Exception:
        return []
    rates = []
    for line in out.splitlines():
        f = line.split()
        if len(f) == 6 and f[0] == "CR":
            units, ns = float(f[2]), float(f[3])
            if ns > 0:
                rates.append(units / ns)
    return rates


# units/ns * 1000 = MB/s ; units/ns * 1e9 = ops/s
base_sha256 = med([r * 1000 for r in baselines_py("sha256-openssl", 1048576, 64)])
base_sha512 = med([r * 1000 for r in baselines_py("sha512-openssl", 1048576, 64)])
base_sod_v = med([r * 1e9 for r in baselines_py("ed-verify-sodium", 0, 2000)])
base_sod_s = med([r * 1e9 for r in baselines_py("ed-sign-sodium", 0, 2000)])


def openssl_speed(args, pattern, groups=(1,)):
    vals = {g: [] for g in groups}
    for _ in range(2):
        try:
            out = subprocess.run(["openssl", "speed", "-elapsed", "-seconds", "2"] + args,
                                 capture_output=True, text=True, timeout=300).stdout
        except Exception:
            return [None] * len(groups)
        m = list(re.finditer(pattern, out))
        if not m:
            return [None] * len(groups)
        for g in groups:
            vals[g].append(float(m[-1].group(g)))
    return [med(vals[g]) for g in groups]


base_aes = openssl_speed(["-bytes", "1200", "-evp", "aes-128-gcm"],
                         r"AES-128-GCM\s+([\d.]+)k")[0]
if base_aes is not None:
    base_aes = base_aes * 1000 / 1e6  # 1000s of bytes/s -> MB/s, as in scripts/bench_p2.py
base_x25519 = openssl_speed(["ecdhx25519"], r"X25519\)\s+[\d.]+s\s+([\d.]+)")[0]
base_ossl_s, base_ossl_v = openssl_speed(["ed25519"],
                                         r"EdDSA \(Ed25519\)\s+[\d.]+s\s+[\d.]+s\s+([\d.]+)\s+([\d.]+)",
                                         groups=(1, 2))


# ── IPC ring (PP = ping-pong with per-RTT TSC histogram, ST = stream) ───────────────────
def pp_p50(name):
    """Median over batches of the exact p50: histogram ticks x (batch ns / batch ticks)."""
    p50s = []
    for line in read(name).splitlines():
        f = line.split()
        if len(f) < 7 or f[0] != "PP":
            continue
        n, ns, ticks = int(f[2]), float(f[3]), float(f[4])
        if ticks == 0:
            continue
        hist = sorted((int(a), int(b)) for a, b in (p.split(":") for p in f[7:]))
        need, acc, p50t = n / 2, 0, hist[-1][0] if hist else 0
        for t, c in hist:
            acc += c
            if acc >= need:
                p50t = t
                break
        p50s.append(p50t * ns / ticks)
    return med(p50s)


def st_nspm(name):
    vals = []
    for line in read(name).splitlines():
        f = line.split()
        if len(f) == 5 and f[0] == "ST" and f[4] == "1":
            vals.append(float(f[3]) / float(f[2]))
    return med(vals)


ipc = {
    "lsc_pp": pp_p50("ipc_lsc_pp_busy.txt"), "c_pp": pp_p50("ipc_c_pp_busy.txt"),
    "cc_pp": pp_p50("ipc_cc_pp_busy.txt"),
    "lsc_stb": st_nspm("ipc_lsc_st_busy.txt"), "c_stb": st_nspm("ipc_c_st_busy.txt"),
    "cc_stb": st_nspm("ipc_cc_st_busy.txt"),
    "lsc_stf": st_nspm("ipc_lsc_st_futex.txt"), "c_stf": st_nspm("ipc_c_st_futex.txt"),
    "lsc_sth": st_nspm("ipc_lsc_st_hybrid.txt"), "c_sth": st_nspm("ipc_c_st_hybrid.txt"),
}


# ── table ───────────────────────────────────────────────────────────────────────────────
def fmt(v, unit):
    if v is None:
        return "not available"
    if unit == "MB/s":
        return f"{v:,.0f} MB/s" if v >= 100 else f"{v:,.1f} MB/s"
    if unit == "/s":
        return f"{v:,.0f} /s"
    if unit == "ns":
        return f"{v:,.0f} ns" if v >= 100 else f"{v:,.1f} ns"
    if unit == "ns/msg":
        return f"{v:,.1f} ns/msg"
    return f"{v:g}"


def verdict(lsc, base, higher_better):
    if lsc is None or base is None or base == 0:
        return "—"
    sp = lsc / base if higher_better else base / lsc
    if sp >= 1:
        return f"**lsc {sp:.2f}× faster**"
    return f"baseline {1 / sp:.2f}× faster"


rows = []


def row(metric, lsc, base, base_label, unit, higher_better=True):
    rows.append(f"| {metric} | {fmt(lsc, unit)} | {fmt(base, unit)} | {base_label} | "
                f"{verdict(lsc, base, higher_better)} |")


row("SHA-256, 64 MiB (scalar)", lsc_sha256, base_sha256, "openssl (hashlib, SHA-NI)", "MB/s")
row("SHA-256, AVX2 8-way (aggregate, 8 msgs)", lsc_x8, base_sha256, "openssl (hashlib, SHA-NI)", "MB/s")
row("SHA-512, 64 MiB", lsc_sha512, base_sha512, "openssl (hashlib)", "MB/s")
row("ed25519 verify", lsc_edv, base_sod_v, "libsodium (PyNaCl)", "/s")
row("ed25519 verify", lsc_edv, base_ossl_v, "openssl (`openssl speed`)", "/s")
row("ed25519 sign", lsc_eds, base_sod_s, "libsodium (PyNaCl)", "/s")
row("ed25519 sign", lsc_eds, base_ossl_s, "openssl (`openssl speed`)", "/s")
row("AES-128-GCM seal, 1,200 B packets", lsc_aes, base_aes, "openssl (`openssl speed`, AES-NI)", "MB/s")
row("X25519", lsc_x25519, base_x25519, "openssl (`openssl speed`)", "/s")
row("HKDF-Expand-Label", lsc_hkdf, None, "no baseline measured", "/s")
row("IPC ping-pong RTT p50, busy-poll", ipc["lsc_pp"], ipc["c_pp"], "gcc -O2 C, no cached idx", "ns", False)
row("IPC ping-pong RTT p50, busy-poll", ipc["lsc_pp"], ipc["cc_pp"], "gcc -O2 C + cached idx", "ns", False)
row("IPC stream, busy-poll", ipc["lsc_stb"], ipc["c_stb"], "gcc -O2 C, no cached idx", "ns/msg", False)
row("IPC stream, busy-poll", ipc["lsc_stb"], ipc["cc_stb"], "gcc -O2 C + cached idx", "ns/msg", False)
row("IPC stream, futex only", ipc["lsc_stf"], ipc["c_stf"], "gcc -O2 C, no cached idx", "ns/msg", False)
row("IPC stream, hybrid", ipc["lsc_sth"], ipc["c_sth"], "gcc -O2 C, no cached idx", "ns/msg", False)

suites = read("suites.txt").strip().replace("\n", " · ")
print(f"## Results — lean-solana-client, {os.environ.get('BENCH_DATE', '')}")
print()
print(f"Machine: {os.environ.get('BENCH_CPU_LABEL', 'see header above')} · "
      f"commit `{os.environ.get('BENCH_COMMIT', '?')}` · "
      f"medians over {REPS} runs, baselines measured on this machine in this run. "
      f"Losses are printed on purpose: the table that shows them is the table people believe.")
print()
print(f"Correctness suites: {suites if suites else 'not run'}")
print()
print("| Benchmark | lsc (pure Lean, own compiler) | Baseline (same machine, same run) | Baseline implementation | Verdict |")
print("|---|---|---|---|---|")
for r in rows:
    print(r)
print()
print("Notes: openssl/libsodium/gcc are baselines and test oracles only — nothing is linked into "
      "lsc output. Python-mediated baselines (hashlib/PyNaCl) carry ~0.1–1 µs/call overhead, which "
      "slightly understates the C libraries on the ed25519 rows. IPC C rows use demo/c/ring_live.c "
      "(same SPSC protocol and output format as the lsc ring); \"cached idx\" adds the same cached "
      "head/tail trick lsc uses. Raw output for every number above: evidence/bench-<date>.txt.")
