#!/usr/bin/env python3
"""Live gossip capture for GOSSIP-LIVE-RUNBOOK.md (stdlib only).

Runs ./out/gossip against a cluster entrypoint, tees its stdout, and records
the first UTC time each runbook milestone is observed into an evidence JSON:

  1 inbound   pkts > 0
  2 pong      pongs > 0           (Agave verify_gossip_addr Ping answered)
  3 pullresp  pullresp > 0 and records > 0
  4 verified  verified > 0 and lastverified_age <= FRESH_S

Pre-flight (recorded in the evidence, never fatal):
  * ip_echo (TCP <entrypoint>:8001): the cluster shred version and the
    public address the entrypoint sees for us. If that differs from the
    advertised IP, the host's egress is NAT'd and the gate will not pass.
  * STUN (UDP) from a socket bound to --bind: the UDP egress address.

The evidence file is rewritten on every milestone, so a crash still leaves
what was reached. No secrets are read or written.
"""
import argparse, datetime, hashlib, json, os, re, socket, struct, subprocess, sys, time, urllib.request

FALLBACK = {"mainnet": "34.83.231.102", "devnet": "35.197.53.105"}   # DoH, 2026-12-05
HOSTS = {"mainnet": "entrypoint.mainnet-beta.solana.com", "devnet": "entrypoint.devnet.solana.com"}
STATUS_RE = re.compile(
    r"(?:t=(?P<t>\d+)s|SUMMARY) nodes=(?P<nodes>\d+) records=(?P<records>\d+) verified=(?P<verified>\d+) "
    r"bad=(?P<bad>\d+) malformed=(?P<malformed>\d+) pkts=(?P<pkts>\d+) pongs=(?P<pongs>\d+) "
    r"pulls=(?P<pulls>\d+) pullresp=(?P<pullresp>\d+) lastverified_age=(?P<age>\d+s|never)")
FRESH_S = 10
MILESTONES = [
    ("1_inbound_packet", lambda c: c["pkts"] > 0),
    ("2_gate_ping_answered", lambda c: c["pongs"] > 0),
    ("3_pull_response", lambda c: c["pullresp"] > 0 and c["records"] > 0),
    ("4_record_verified_fresh", lambda c: c["verified"] > 0 and c["age"] is not None and c["age"] <= FRESH_S),
]


def utc():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.%fZ")


def doh_a(name):
    req = urllib.request.Request(f"https://cloudflare-dns.com/dns-query?name={name}&type=A",
                                 headers={"accept": "application/dns-json"})
    with urllib.request.urlopen(req, timeout=8) as r:
        ans = json.load(r).get("Answer", [])
    ips = [a["data"] for a in ans if a.get("type") == 1]
    return ips[0] if ips else None


def ip_echo(ip, port=8001, timeout=6):
    """Agave ip_echo: 4 zero bytes + IpEchoServerMessage{tcp[4],udp[4]} + '\\n'.
    Reply: 4-byte header + IpAddr (u32 tag, 4|16 bytes) + Option<u16> shred."""
    with socket.create_connection((ip, port), timeout=timeout) as s:
        s.sendall(bytes(4) + struct.pack("<8H", *([0] * 8)) + b"\n")
        d = b""
        while True:
            c = s.recv(256)
            if not c:
                break
            d += c
    b = d[4:]
    tag = struct.unpack_from("<I", b)[0]
    addr = socket.inet_ntoa(b[4:8]) if tag == 0 else socket.inet_ntop(socket.AF_INET6, b[4:20])
    o = 8 if tag == 0 else 20
    shred = struct.unpack_from("<H", b, o + 1)[0] if b[o] == 1 else None
    return {"observed_public_ip": addr, "shred_version": shred}


def stun(bind_ip, server=("74.125.250.129", 19302), timeout=3):
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.settimeout(timeout)
    s.bind((bind_ip or "0.0.0.0", 0))
    tid = os.urandom(12)
    s.sendto(struct.pack(">HHI", 1, 0, 0x2112A442) + tid, server)
    d, _ = s.recvfrom(2048)
    i = 20
    while i + 4 <= len(d):
        t, l = struct.unpack_from(">HH", d, i)
        v = d[i + 4:i + 4 + l]
        if t == 0x20:
            port = struct.unpack(">H", v[2:4])[0] ^ 0x2112
            ip = struct.unpack(">I", v[4:8])[0] ^ 0x2112A442
            return {"udp_egress": f"{socket.inet_ntoa(struct.pack('>I', ip))}:{port}",
                    "local_port": s.getsockname()[1]}
        i += 4 + l + (-l % 4)
    return None


def fly_global_services():
    try:
        return socket.getaddrinfo("fly-global-services", None, socket.AF_INET)[0][4][0]
    except OSError:
        return None


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    return h.hexdigest()


def run_once(a, outdir):
    entry = a.entrypoint
    entry_src = "arg"
    if not entry:
        try:
            entry, entry_src = doh_a(HOSTS[a.cluster]), "doh"
        except Exception:
            entry = None
        if not entry:
            entry, entry_src = FALLBACK[a.cluster], "fallback-constant"
    bind = a.bind
    if bind == "auto":
        bind = fly_global_services() if os.environ.get("FLY_APP_NAME") else None
    pre = {}
    try:
        pre["ip_echo"] = ip_echo(entry)
    except Exception as e:
        pre["ip_echo"] = {"error": repr(e)}
    try:
        pre["stun"] = stun(bind)
    except Exception as e:
        pre["stun"] = {"error": repr(e)}
    shred = a.shred if a.shred is not None else pre["ip_echo"].get("shred_version")
    advert = a.advert
    if advert == "auto":
        ip = pre["ip_echo"].get("observed_public_ip")
        advert = f"{ip}:{a.port}" if ip else None
    warnings = []
    if advert:
        adv_ip = advert.split(":")[0]
        seen = pre["ip_echo"].get("observed_public_ip")
        if seen and seen != adv_ip:
            warnings.append(f"TCP egress seen by the entrypoint is {seen}, advertised {adv_ip}: egress NAT")
        st = (pre.get("stun") or {}).get("udp_egress")
        if st and st.split(":")[0] != adv_ip:
            warnings.append(f"UDP egress (STUN) is {st}, advertised {adv_ip}: the gate's Pong will come from the wrong address")
    else:
        warnings.append("no advert= endpoint: pulls carry 0.0.0.0 and Agave drops them (verify_gossip_addr)")
    cmd = [a.binary, a.cluster if a.cluster == "mainnet" else "devnet", f"dur={a.dur}", f"ip={entry}"]
    if advert:
        cmd.append(f"advert={advert}")
    if shred is not None:
        cmd.append(f"shred={shred}")
    if bind:
        cmd.append(f"bind={bind}")
    start = utc()
    stem = start.replace(":", "").replace(".", "_")
    log_path = os.path.join(outdir, f"gossip-{stem}.log")
    ev_path = os.path.join(outdir, f"evidence-{stem}.json")
    ev = {
        "runbook": "GOSSIP-LIVE-RUNBOOK.md", "started_utc": start, "command": " ".join(cmd),
        "cluster": a.cluster, "entrypoint": entry, "entrypoint_source": entry_src,
        "advertised": advert, "bind": bind, "shred_version": shred,
        "binary_sha256": sha256(a.binary), "git_commit": os.environ.get("GIT_COMMIT"),
        "host": {k: os.environ.get(k) for k in ("FLY_APP_NAME", "FLY_MACHINE_ID", "FLY_REGION",
                                                "FLY_PUBLIC_IP", "HCLOUD_SERVER")} | {"hostname": socket.gethostname()},
        "preflight": pre, "warnings": warnings, "header": None, "id": None,
        "milestones": {name: None for name, _ in MILESTONES}, "last_status": None,
        "summary": None, "exit_code": None, "ended_utc": None, "log_file": os.path.basename(log_path),
    }

    def save():
        tmp = ev_path + ".tmp"
        with open(tmp, "w") as f:
            json.dump(ev, f, indent=2)
        os.replace(tmp, ev_path)

    save()
    for w in warnings:
        print(f"[capture] WARNING {w}", flush=True)
    print(f"[capture] {start} running: {ev['command']}", flush=True)
    with open(log_path, "w") as log:
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)
        for line in p.stdout:
            now = utc()
            log.write(line)
            log.flush()
            sys.stdout.write(line)
            sys.stdout.flush()
            line = line.rstrip("\n")
            if line.startswith("gossip-client"):
                ev["header"] = line
            elif line.startswith("id="):
                ev["id"] = line[3:]
            m = STATUS_RE.search(line)
            if not m:
                continue
            c = {k: int(v) for k, v in m.groupdict().items() if k not in ("t", "age") and v is not None}
            c["age"] = None if m["age"] == "never" else int(m["age"][:-1])
            ev["last_status"] = line
            if line.startswith("SUMMARY"):
                ev["summary"] = line
            changed = False
            for name, pred in MILESTONES:
                if ev["milestones"][name] is None and pred(c):
                    ev["milestones"][name] = {"first_seen_utc": now, "line": line}
                    print(f"[capture] MILESTONE {name} at {now}", flush=True)
                    changed = True
            if changed or line.startswith("SUMMARY"):
                save()
        ev["exit_code"] = p.wait()
    ev["ended_utc"] = utc()
    ev["reached"] = [n for n, _ in MILESTONES if ev["milestones"][n]]
    ev["passed_gate_end_to_end"] = ev["milestones"]["4_record_verified_fresh"] is not None
    save()
    print(f"[capture] done: reached {ev['reached'] or 'no milestones'}; evidence {ev_path}", flush=True)
    return ev


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cluster", default=os.environ.get("CLUSTER", "mainnet"), choices=["mainnet", "devnet"])
    ap.add_argument("--advert", default=os.environ.get("ADVERT") or (
        f"{os.environ['ADVERT_IP']}:8001" if os.environ.get("ADVERT_IP") else "auto"),
        help="A.B.C.D:PORT to advertise, or 'auto' (the address ip_echo reports; right on a 1:1 public-IP VPS)")
    ap.add_argument("--port", type=int, default=8001, help="port used with --advert auto")
    ap.add_argument("--bind", default=os.environ.get("BIND", "auto"),
                    help="local IPv4 to bind; 'auto' = fly-global-services on Fly, else 0.0.0.0")
    ap.add_argument("--entrypoint", default=os.environ.get("ENTRYPOINT_IP"))
    ap.add_argument("--shred", type=int, default=int(os.environ["SHRED"]) if os.environ.get("SHRED") else None,
                    help="cluster shred version (default: learned from ip_echo)")
    ap.add_argument("--dur", type=int, default=int(os.environ.get("DUR", "900")))
    ap.add_argument("--binary", default=os.environ.get("GOSSIP_BIN", "./out/gossip"))
    ap.add_argument("--out", default=os.environ.get("EVIDENCE_DIR", "evidence/live"))
    ap.add_argument("--loop", action="store_true", default=os.environ.get("LOOP") == "1",
                    help="restart after each window (each run gets its own evidence file)")
    a = ap.parse_args()
    if a.bind in ("", "none", "0.0.0.0"):
        a.bind = None
    os.makedirs(a.out, exist_ok=True)
    while True:
        run_once(a, a.out)
        if not a.loop:
            break
        time.sleep(5)


if __name__ == "__main__":
    main()
