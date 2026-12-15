#!/usr/bin/env python3
"""Deploy a Solana program to devnet through 0tx.io/draft, with no SOL held.

draft (https://0tx.io/draft/llms.txt) reserves a program ID, accepts the built
`.so`, and pays the devnet rent from a pooled lease. Flow:

  1. POST /draft/v1/programs            reserve: program_id + lease_secret
  2. build with that program_id         cargo-build-sbf --arch v3 (sBPF v3+)
  3. PUT  /draft/v1/programs/<id>       upload the .so (202, deploys in background)
  4. GET  /draft/v1/programs/<id>       poll until status == deployed

Commands (stdlib only):

  draft_deploy.py info                 live terms and pool state (read-only)
  draft_deploy.py status <lease_id>    poll one lease (read-only)
  draft_deploy.py deploy               reserve, build, upload, poll
  draft_deploy.py close <lease_id>     DELETE the lease and return the rent

`deploy` reserves a real lease on a third-party service and uploads the .so, so
it never runs implicitly. Only documented endpoints are called: 0tx.io bans IPs
that probe other paths. Rate limit is 60 requests/min; polling is every 3 s.

The lease secret is written to ``--lease-file`` (mode 0600) and never printed.
This is devnet only. Nothing here signs a transaction or holds a key.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
import urllib.error
import urllib.request

BASE = "https://0tx.io/draft/v1"
UA = "lean-solana-client-draft-deploy/1"
CRATE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "programs", "p-agent-registry")
SO_NAME = "p_agent_registry.so"


def call(method, path, body=None, headers=None, raw=None):
    url = BASE + path
    data = raw if raw is not None else (json.dumps(body).encode() if body is not None else None)
    h = {"User-Agent": UA, "Accept": "application/json"}
    if body is not None:
        h["Content-Type"] = "application/json"
    if raw is not None:
        h["Content-Type"] = "application/octet-stream"
    h.update(headers or {})
    req = urllib.request.Request(url, data=data, method=method, headers=h)
    try:
        with urllib.request.urlopen(req, timeout=120) as r:
            return r.status, json.loads(r.read() or b"{}")
    except urllib.error.HTTPError as e:
        raw_body = e.read()
        try:
            return e.code, json.loads(raw_body)
        except ValueError:
            return e.code, {"error": "non_json", "message": raw_body[:200].decode("utf-8", "replace")}


def elf_is_sbpf_v3(path):
    """draft rejects sBPF v0/v1/v2: ELF64 little-endian, e_machine 247, e_flags >= 3."""
    with open(path, "rb") as fh:
        head = fh.read(0x34)
    if head[:4] != b"\x7fELF" or head[4] != 2 or head[5] != 1:
        return False, "not a 64-bit little-endian ELF"
    machine = int.from_bytes(head[0x12:0x14], "little")
    flags = int.from_bytes(head[0x30:0x34], "little")
    if machine != 247:
        return False, f"e_machine {machine}, expected 247 (SBF)"
    if flags < 3:
        return False, f"e_flags {flags} is sBPF v{flags}; build with --arch v3"
    return True, f"sBPF v{flags}"


def build(program_id):
    env = dict(os.environ, P_AGENT_REGISTRY_ID=program_id)
    print(f"building {SO_NAME} for {program_id} (cargo-build-sbf --arch v3)")
    subprocess.run(["cargo-build-sbf", "--arch", "v3"], cwd=CRATE, env=env, check=True)
    return os.path.join(CRATE, "target", "deploy", SO_NAME)


def cmd_info(_a):
    code, d = call("GET", "/info")
    print(json.dumps(d, indent=2))
    return 0 if code == 200 else 1


def cmd_status(a):
    code, d = call("GET", f"/programs/{a.lease_id}")
    print(json.dumps(d, indent=2))
    return 0 if code == 200 else 1


def poll(lease_id, timeout):
    deadline = time.time() + timeout
    last = None
    while time.time() < deadline:
        code, d = call("GET", f"/programs/{lease_id}")
        if code != 200:
            sys.exit(f"status poll failed: HTTP {code} {d}")
        state = (d.get("status"), d.get("bytes_written"))
        if state != last:
            print(f"  status={d.get('status')} bytes={d.get('bytes_written')}/{d.get('binary_bytes')}")
            last = state
        if d.get("status") in ("deployed", "failed"):
            return d
        time.sleep(3)
    sys.exit("timed out waiting for deploy")


def cmd_deploy(a):
    code, info = call("GET", "/info")
    if code != 200 or info.get("paused") or not info.get("pool", {}).get("in_stock"):
        sys.exit(f"draft is not accepting leases right now: HTTP {code} {info}")
    if not info.get("free"):
        sys.exit(f"draft now charges {info.get('price_usdc')} USDC (x402); this script only handles the free tier")
    print(f"draft is free: {info['pool']['available_slots']} slots, lease {info['limits']['lease_days']} days")

    if os.path.exists(a.lease_file):
        sys.exit(f"{a.lease_file} exists: an earlier lease is recorded there. Close it or remove the file first.")

    code, lease = call("POST", "/programs", {"max_bytes": a.max_bytes})
    if code != 201:
        sys.exit(f"reserve failed: HTTP {code} {lease}")
    record = {k: lease[k] for k in ("id", "program_id", "lease_secret", "expires_at", "explorer", "preview_url")}
    fd = os.open(a.lease_file, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "w") as fh:
        json.dump(record, fh, indent=2)
    print(f"reserved {record['program_id']} (lease {record['id']}, expires {record['expires_at']})")
    print(f"lease secret saved to {a.lease_file} (not printed)")

    so = build(record["program_id"])
    ok, why = elf_is_sbpf_v3(so)
    if not ok:
        sys.exit(f"refusing to upload: {why}")
    blob = open(so, "rb").read()
    print(f"uploading {len(blob)} bytes, {why}, sha256 {hashlib.sha256(blob).hexdigest()}")
    code, up = call("PUT", f"/programs/{record['id']}", raw=blob,
                    headers={"Authorization": f"Bearer {record['lease_secret']}"})
    if code != 202:
        sys.exit(f"upload failed: HTTP {code} {up}")

    d = poll(record["id"], a.timeout)
    if d.get("status") != "deployed":
        sys.exit(f"deploy failed: {d.get('error')} (retryable={d.get('retryable')})")
    print("deployed on devnet")
    print(f"  program  {d.get('explorer')}")
    print(f"  deploy tx {d.get('last_deploy_explorer')}")
    print(f"  preview  {d.get('preview_url')}")
    print(f"  expires  {d.get('expires_at')}")
    return 0


def cmd_close(a):
    secret = json.load(open(a.lease_file))["lease_secret"]
    code, d = call("DELETE", f"/programs/{a.lease_id}", headers={"Authorization": f"Bearer {secret}"})
    print(json.dumps(d, indent=2))
    return 0 if code in (200, 202) else 1


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--lease-file", default=".draft-lease.json")
    sub = p.add_subparsers(dest="cmd", required=True)
    sub.add_parser("info").set_defaults(fn=cmd_info)
    s = sub.add_parser("status"); s.add_argument("lease_id"); s.set_defaults(fn=cmd_status)
    s = sub.add_parser("deploy")
    s.add_argument("--max-bytes", type=int, default=65536, help="upper bound for the .so; smaller reserves less rent")
    s.add_argument("--timeout", type=int, default=300)
    s.set_defaults(fn=cmd_deploy)
    s = sub.add_parser("close"); s.add_argument("lease_id"); s.set_defaults(fn=cmd_close)
    a = p.parse_args()
    sys.exit(a.fn(a))


if __name__ == "__main__":
    main()
