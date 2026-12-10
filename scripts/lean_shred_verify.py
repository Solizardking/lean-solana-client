#!/usr/bin/env python3
"""Lean Shred Verifier: check captured Solana shreds against a trusted leader schedule.

  lean-shred-verify --leader-schedule schedule.json CAPTURE [CAPTURE ...]

CAPTURE is a raw shred file (one payload), a directory of them, or a classic
libpcap file (tcpdump -w). Each shred is parsed and checked by the Lean backend
(Agave v4.4.2 Merkle layout): exact length, supported variant, Merkle root
rebuilt from the in-shred proof, and a strict ed25519 leader signature over
that root, with the leader taken from the schedule for the shred's own slot.

Prints one JSON receipt (schema lsc.shred-batch-receipt.v1): per slot and FEC
set the Merkle root and the leader-signature result, every rejected input with
its reason, and the checks this tool did not perform. Nothing is signed or sent.

Exit codes: 0 every shred verified and no FEC set has two signed roots; 1 any
shred rejected or unverifiable, conflicting roots, or no shreds found; 2 usage
or operational failure (bad schedule, unreadable or truncated capture).
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import shred_receipt as single  # noqa: E402  (same directory; the Lean backend bridge)

SCHEMA = "lsc.shred-batch-receipt.v1"
TOOL = "lean-shred-verify"
AGAVE_LAYOUT = "agave-v4.4.2-merkle-shreds"
DATA_PAYLOAD, CODE_PAYLOAD, NONCE = 1203, 1228, 4
SHRED_SIZES = {DATA_PAYLOAD, CODE_PAYLOAD, DATA_PAYLOAD + NONCE, CODE_PAYLOAD + NONCE}
MAX_FILE_PAYLOAD = CODE_PAYLOAD + NONCE
MAX_SCHEDULE_BYTES = 64 << 20
MAX_LISTED_REJECTIONS = 1000
ZERO_KEY = bytes(32)  # small-order point: strict ed25519 always fails, so parse and proof still run
DATA_COMPLETE, LAST_IN_SLOT = 0x40, 0xC0


class UsageError(Exception):
    pass


# ----------------------------------------------------------------- base58 --
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
B58_INDEX = {c: i for i, c in enumerate(B58)}


def b58decode(s):
    if not isinstance(s, str) or not 32 <= len(s) <= 44:
        raise ValueError("not a base58 public key")
    n = 0
    for c in s:
        if c not in B58_INDEX:
            raise ValueError("not a base58 public key")
        n = n * 58 + B58_INDEX[c]
    pad = len(s) - len(s.lstrip("1"))
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    out = b"\x00" * pad + raw
    if len(out) != 32:
        raise ValueError("public key must decode to 32 bytes")
    return out


def b58encode(b):
    n = int.from_bytes(b, "big")
    out = ""
    while n:
        n, r = divmod(n, 58)
        out = B58[r] + out
    return "1" * (len(b) - len(b.lstrip(b"\x00"))) + out


def leader_key(value):
    if isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdefABCDEF" for c in value):
        return bytes.fromhex(value)
    return b58decode(value)


# -------------------------------------------------------- leader schedule --
def _slot(v):
    if isinstance(v, bool) or not isinstance(v, (int, str)):
        raise ValueError("slot must be an integer")
    if isinstance(v, str):
        if not v.isdigit() or len(v) > 20:
            raise ValueError("slot must be an unsigned integer")
        v = int(v)
    if not 0 <= v < 2**64:
        raise ValueError("slot out of range")
    return v


def load_schedule(path, epoch_first_slot=None, first_slot=None):
    """Return (slot -> 32-byte key, description). Accepts:
    - `solana leader-schedule --output json`: {"epoch": N, "leaderScheduleEntries": [{"slot", "leader"}]}
    - RPC getLeaderSchedule result (optionally the whole JSON-RPC response): {"<leader>": [relative slot, ...]}
      with --epoch-first-slot
    - RPC getSlotLeaders result: ["<leader>", ...] with --first-slot
    - {"slots": {"<slot>": "<leader>"}} or [{"slot", "leader"}]
    Leaders are base58 or 64 hex characters."""
    with open(path, "rb") as f:
        raw = f.read(MAX_SCHEDULE_BYTES + 1)
    if len(raw) > MAX_SCHEDULE_BYTES:
        raise UsageError("leader schedule is larger than 64 MiB")
    try:
        doc = json.loads(raw)
    except ValueError as exc:
        raise UsageError(f"leader schedule is not JSON: {exc}") from None
    if isinstance(doc, dict) and "result" in doc and "jsonrpc" in doc:
        doc = doc["result"]
    entries, fmt, epoch = [], None, None
    try:
        if isinstance(doc, dict) and isinstance(doc.get("leaderScheduleEntries"), list):
            fmt, epoch = "solana-cli-leader-schedule", doc.get("epoch")
            entries = [(_slot(e["slot"]), leader_key(e["leader"])) for e in doc["leaderScheduleEntries"]]
        elif isinstance(doc, dict) and isinstance(doc.get("slots"), dict):
            fmt = "slot-map"
            entries = [(_slot(k), leader_key(v)) for k, v in doc["slots"].items()]
        elif isinstance(doc, list) and doc and all(isinstance(e, dict) for e in doc):
            fmt = "slot-list"
            entries = [(_slot(e["slot"]), leader_key(e["leader"])) for e in doc]
        elif isinstance(doc, list) and doc and all(isinstance(e, str) for e in doc):
            if first_slot is None:
                raise UsageError("a getSlotLeaders list needs --first-slot")
            fmt = "rpc-get-slot-leaders"
            entries = [(_slot(first_slot + i), leader_key(e)) for i, e in enumerate(doc)]
        elif isinstance(doc, dict) and doc and all(isinstance(v, list) for v in doc.values()):
            if epoch_first_slot is None:
                raise UsageError("a getLeaderSchedule map holds epoch-relative slots: pass --epoch-first-slot")
            fmt = "rpc-get-leader-schedule"
            for k, rel in doc.items():
                key = leader_key(k)
                entries += [(_slot(epoch_first_slot + _slot(r)), key) for r in rel]
        else:
            raise UsageError("unrecognised leader schedule format")
    except (KeyError, TypeError, ValueError) as exc:
        raise UsageError(f"bad leader schedule entry: {exc}") from None
    sched = {}
    for s, k in entries:
        if sched.get(s, k) != k:
            raise UsageError(f"leader schedule names two leaders for slot {s}")
        sched[s] = k
    if not sched:
        raise UsageError("leader schedule is empty")
    desc = {"path": str(path), "sha256": hashlib.sha256(raw).hexdigest(), "format": fmt,
            "slots": len(sched), "first_slot": str(min(sched)), "last_slot": str(max(sched))}
    if epoch is not None:
        desc["epoch"] = epoch
    return sched, desc


# ------------------------------------------------------------- captures --
PCAP_MAGIC = {b"\xd4\xc3\xb2\xa1": "<", b"\xa1\xb2\xc3\xd4": ">", b"\x4d\x3c\xb2\xa1": "<", b"\xa1\xb2\x3c\x4d": ">"}
PCAPNG_MAGIC = b"\x0a\x0d\x0d\x0a"


def _udp_from_ip(buf, skipped):
    """Return (dst_port, payload) for a UDP datagram in an IPv4/IPv6 packet, else None."""
    if len(buf) < 1:
        return None
    ver = buf[0] >> 4
    if ver == 4:
        if len(buf) < 20:
            return None
        ihl = (buf[0] & 0x0F) * 4
        total = struct.unpack(">H", buf[2:4])[0]
        frag = struct.unpack(">H", buf[6:8])[0]
        if buf[9] != 17:
            return None
        if frag & 0x3FFF:
            skipped["ip_fragment"] = skipped.get("ip_fragment", 0) + 1
            return None
        seg = buf[ihl:min(total, len(buf))] if total >= ihl else b""
    elif ver == 6:
        if len(buf) < 40 or buf[6] != 17:
            if len(buf) >= 40:
                skipped["ipv6_not_plain_udp"] = skipped.get("ipv6_not_plain_udp", 0) + 1
            return None
        plen = struct.unpack(">H", buf[4:6])[0]
        seg = buf[40:40 + plen]
    else:
        return None
    if len(seg) < 8:
        return None
    dport, ulen = struct.unpack(">2xHH", seg[:6])
    if ulen < 8:
        return None
    payload = seg[8:ulen]
    if len(payload) != ulen - 8:
        skipped["truncated_capture"] = skipped.get("truncated_capture", 0) + 1
        return None
    return dport, payload


def _link_to_ip(linktype, frame):
    if linktype == 1:  # Ethernet, with optional 802.1Q / 802.1ad tags
        off, et = 12, None
        while len(frame) >= off + 2:
            et = struct.unpack(">H", frame[off:off + 2])[0]
            if et in (0x8100, 0x88A8):
                off += 4
                continue
            break
        return frame[off + 2:] if et in (0x0800, 0x86DD) else None
    if linktype == 113:  # Linux cooked (SLL)
        return frame[16:] if len(frame) >= 16 and struct.unpack(">H", frame[14:16])[0] in (0x0800, 0x86DD) else None
    if linktype == 276:  # Linux cooked v2 (SLL2)
        return frame[20:] if len(frame) >= 20 and struct.unpack(">H", frame[0:2])[0] in (0x0800, 0x86DD) else None
    if linktype in (12, 14, 101):  # raw IP
        return frame
    if linktype == 0:  # BSD loopback: 4-byte host-order address family
        return frame[4:]
    raise UsageError(f"unsupported pcap link type {linktype}")


def read_pcap(f, endian, ports, skipped):
    hdr = f.read(20)
    if len(hdr) != 20:
        raise UsageError("truncated pcap header")
    snaplen, linktype = struct.unpack(endian + "II", hdr[12:20])
    linktype &= 0x0FFFFFFF
    n = 0
    while True:
        rec = f.read(16)
        if not rec:
            return
        if len(rec) != 16:
            raise UsageError("truncated pcap record")
        incl, orig = struct.unpack(endian + "8xII", rec)
        if incl > max(snaplen, 262144):
            raise UsageError("pcap record larger than its snaplen")
        frame = f.read(incl)
        if len(frame) != incl:
            raise UsageError("truncated pcap record")
        n += 1
        if incl < orig:
            skipped["truncated_capture"] = skipped.get("truncated_capture", 0) + 1
            continue
        ip = _link_to_ip(linktype, frame)
        udp = _udp_from_ip(ip, skipped) if ip is not None else None
        if udp is None:
            skipped["not_udp"] = skipped.get("not_udp", 0) + 1
            continue
        dport, payload = udp
        if ports and dport not in ports:
            skipped["other_port"] = skipped.get("other_port", 0) + 1
            continue
        if len(payload) not in SHRED_SIZES:
            skipped["not_shred_sized"] = skipped.get("not_shred_sized", 0) + 1
            continue
        yield f"packet {n}", payload


class HashingReader:
    """Stream a capture while hashing it, so large pcaps are never held in memory."""
    def __init__(self, f, h):
        self.f, self.h = f, h

    def read(self, n):
        b = self.f.read(n)
        self.h.update(b)
        return b


def iter_captures(paths, ports, sources, skipped, glob="*"):
    """Yield (source label, payload). Directories are read in name order (files matching glob); only regular
    files count, and every one of them is treated as input: a non-shred file is rejected, not ignored."""
    files = []
    for p in paths:
        p = Path(p)
        st = p.stat()
        if stat.S_ISDIR(st.st_mode):
            files += sorted(q for q in p.glob(glob) if q.is_file() and not q.name.startswith("."))
        elif stat.S_ISREG(st.st_mode):
            files.append(p)
        else:
            raise UsageError(f"{p} is not a regular file or directory")
    if not files:
        raise UsageError("no capture files found")
    for path in files:
        h = hashlib.sha256()
        with open(path, "rb") as f:
            magic = f.read(4)
            h.update(magic)
            if magic == PCAPNG_MAGIC:
                raise UsageError(f"{path}: pcapng is not supported; capture with `tcpdump -w` or convert with `editcap -F pcap`")
            if magic in PCAP_MAGIC:
                count = 0
                for label, payload in read_pcap(HashingReader(f, h), PCAP_MAGIC[magic], ports, skipped):
                    count += 1
                    yield f"{path}:{label}", payload
                if f.read(1):
                    raise UsageError(f"{path}: trailing bytes after the last pcap record")
                sources.append({"path": str(path), "format": "pcap", "sha256": h.hexdigest(), "shred_candidates": count})
            else:
                payload = magic + f.read(MAX_FILE_PAYLOAD + 1 - len(magic))
                sources.append({"path": str(path), "format": "raw", "sha256": hashlib.sha256(payload).hexdigest(),
                                "shred_candidates": 1})
                yield str(path), payload


# ---------------------------------------------------------------- verify --
def peek(payload):
    """Header fields read in Python only to pick the leader and annotate; the Lean backend re-parses and
    is authoritative (it rejects a slot that differs from the one we look up)."""
    if len(payload) < 83:
        return None
    variant = payload[64]
    slot, index, version, fec = struct.unpack("<QIHI", payload[65:83])
    return {"variant": variant, "slot": slot, "index": index, "version": version, "fec": fec}


def strip_nonce(payload):
    """Repair responses append a 4-byte nonce to the shred payload; Turbine packets carry none."""
    if len(payload) < 65:
        return payload, False
    hi = payload[64] & 0xF0
    size = DATA_PAYLOAD if hi in (0x90, 0xB0) else CODE_PAYLOAD if hi in (0x60, 0x70) else None
    if size and len(payload) == size + NONCE:
        return payload[:size], True
    return payload, False


def verify(paths, schedule, ports=(), expected_version=None, per_shred=False, glob="*"):
    sources, skipped = [], {}
    seen = set()
    totals = {"inputs": 0, "duplicates": 0, "verified": 0, "rejected": 0, "unverified": 0, "repair_nonce_stripped": 0}
    by_reason, rejected, shreds = {}, [], []
    slots = {}
    versions, resigned_verified = set(), 0

    def reject(src, sha, reason, status="rejected"):
        totals[status] += 1
        by_reason[reason] = by_reason.get(reason, 0) + 1
        if len(rejected) < MAX_LISTED_REJECTIONS:
            rejected.append({"source": src, "status": status, "reason": reason, "payload_sha256": sha})

    for src, payload in iter_captures(paths, set(ports), sources, skipped, glob):
        totals["inputs"] += 1
        payload, stripped = strip_nonce(payload)
        totals["repair_nonce_stripped"] += stripped
        sha = hashlib.sha256(payload).hexdigest()
        if sha in seen:
            totals["duplicates"] += 1
            continue
        seen.add(sha)
        hdr = peek(payload)
        if hdr is not None:
            versions.add(hdr["version"])
        if hdr is not None and expected_version is not None and hdr["version"] != expected_version:
            reject(src, sha, "shred_version_mismatch")
            continue
        leader = schedule.get(hdr["slot"]) if hdr else None
        r = single.receipt_for(payload, hdr["slot"] if hdr else 0, leader or ZERO_KEY)
        entry = {"source": src, "payload_sha256": sha, "status": r["status"], "reason": r["reason"],
                 "slot": r["slot"], "shred": r["shred"], "merkle_root": r["merkle_root"]}
        if r["status"] == "verified":
            totals["verified"] += 1
        elif leader is None and r["reason"] == "invalid_leader_signature":
            # Structure and Merkle proof passed; no trusted leader for this slot.
            entry.update(status="unverified", reason="slot_not_in_leader_schedule")
            reject(src, sha, "slot_not_in_leader_schedule", "unverified")
        else:
            reject(src, sha, r["reason"])
        if per_shred:
            shreds.append(entry)
        # Aggregate shreds whose header and Merkle proof passed: verified, bad leader signature, or no leader.
        if r["shred"] is None or entry["reason"] not in (None, "invalid_leader_signature", "slot_not_in_leader_schedule"):
            continue
        sh = r["shred"]
        slot = int(r["slot"])
        S = slots.setdefault(slot, {"fec": {}, "last_index": None})
        F = S["fec"].setdefault(sh["fec_set_index"], {"roots": set(), "data": set(), "code": set(), "num_data": set(),
                                                    "num_code": set(), "verified": 0, "bad_signature": 0, "no_leader": 0})
        if r["status"] == "verified":
            F["verified"] += 1
            F["roots"].add(r["merkle_root"])
            resigned_verified += sh["resigned"]
        elif entry["status"] == "unverified":
            F["no_leader"] += 1
        else:
            F["bad_signature"] += 1
        if sh["kind"] == "data":
            F["data"].add(sh["erasure_shard_index"])
            if r["status"] == "verified" and (payload[85] & LAST_IN_SLOT) == LAST_IN_SLOT:
                S["last_index"] = sh["index"] if S["last_index"] is None else min(S["last_index"], sh["index"])
        else:
            nd, nc, pos = struct.unpack("<HHH", payload[83:89])
            F["code"].add(pos)
            F["num_data"].add(nd)
            F["num_code"].add(nc)

    if not sources:
        raise UsageError("no capture files found")
    out_slots = []
    conflicts = 0
    for slot in sorted(slots):
        S = slots[slot]
        leader = schedule.get(slot)
        fecs, data_seen = [], 0
        for fec in sorted(S["fec"]):
            F = S["fec"][fec]
            roots = sorted(F["roots"])
            nd = next(iter(F["num_data"])) if len(F["num_data"]) == 1 else None
            nc = next(iter(F["num_code"])) if len(F["num_code"]) == 1 else None
            data_present = len([i for i in F["data"] if nd is None or i < nd])
            data_seen += data_present
            if nd is None:
                completeness = "unknown_without_coding_header"
            elif data_present >= nd:
                completeness = "all_data_shreds_present"
            elif data_present + len(F["code"]) >= nd:
                completeness = "recoverable_but_recovery_not_implemented"
            else:
                completeness = "insufficient_shreds"
            if len(roots) > 1:
                conflicts += 1
            sig = ("verified" if F["verified"] and not F["bad_signature"] else
                   "failed" if F["bad_signature"] and not F["verified"] else
                   "mixed" if F["verified"] else "no_trusted_leader")
            fecs.append({
                "fec_set_index": fec,
                "merkle_root": roots[0] if len(roots) == 1 else None,
                "conflicting_merkle_roots": roots if len(roots) > 1 else [],
                "leader_signature": sig,
                "shreds_verified": F["verified"], "shreds_bad_signature": F["bad_signature"],
                "shreds_without_trusted_leader": F["no_leader"],
                "data_shreds_seen": len(F["data"]), "coding_shreds_seen": len(F["code"]),
                "num_data_shreds": nd, "num_coding_shreds": nc, "completeness": completeness,
            })
        last = S["last_index"]
        out_slots.append({
            "slot": str(slot),
            "leader": b58encode(leader) if leader else None,
            "fec_sets": fecs,
            "last_shred_in_slot_seen": last is not None,
            "last_data_shred_index": last,
            "slot_complete_without_recovery": (last is not None and data_seen >= last + 1
                                               and all(f["completeness"] == "all_data_shreds_present" for f in fecs)) or False,
        })

    not_checked = [
        {"check": "leader_schedule_authenticity",
         "detail": "The leader schedule is operator input; its stake-weighted derivation was not recomputed."},
        {"check": "retransmitter_signature",
         "detail": f"{resigned_verified} verified shred(s) are resigned and carry a retransmitter signature. It was not "
                   "verified: that needs the Turbine retransmit tree and the retransmitter's identity."},
        {"check": "chained_merkle_root_linkage",
         "detail": "The chained root each FEC set carries for its predecessor was not compared."},
        {"check": "erasure_recovery_and_entry_reassembly",
         "detail": "Reed-Solomon recovery and entry reassembly are not implemented; completeness is counted, not rebuilt."},
        {"check": "full_agave_sanitization",
         "detail": "Per-slot index caps and parent-offset checks are not mirrored."},
        {"check": "transaction_execution_and_consensus",
         "detail": "No replay, bank hash, fork choice or finality check."},
    ]
    if expected_version is None:
        not_checked.insert(1, {"check": "expected_shred_version",
                               "detail": f"Pass --expected-shred-version to reject other networks; observed {sorted(versions)}."})

    clean = totals["verified"] > 0 and not totals["rejected"] and not totals["unverified"] and not conflicts
    receipt = {
        "schema": SCHEMA,
        "status": "verified" if clean else "partial" if totals["verified"] else "rejected" if totals["inputs"] else "empty",
        "tool": tool_info(),
        "inputs": {"captures": sources, "skipped_packets": skipped, "directory_glob": glob,
                   "ports": sorted(ports) or None, "expected_shred_version": expected_version},
        "totals": {**totals, "unique": totals["inputs"] - totals["duplicates"], "by_reason": by_reason,
                   "fec_sets_with_conflicting_roots": conflicts},
        "slots": out_slots,
        "rejected": rejected,
        "rejected_truncated": max(0, totals["rejected"] + totals["unverified"] - len(rejected)),
        "not_checked": not_checked,
    }
    if per_shred:
        receipt["shreds"] = shreds
    return receipt, clean


def tool_info():
    here = Path(__file__).resolve().parent
    info = {"name": TOOL, "layout": AGAVE_LAYOUT, "backend": str(single.BACKEND)}
    for cand in (here.parent / "BUILDINFO.json",):
        if cand.is_file():
            try:
                info["build"] = json.loads(cand.read_text())
            except ValueError:
                pass
    try:
        info["backend_sha256"] = hashlib.sha256(Path(single.BACKEND).read_bytes()).hexdigest()
    except OSError:
        info["backend_sha256"] = None
    return info


def self_test():
    """Run against the bundled Agave fixtures; exit 0 only if all 64 verify under one root."""
    here = Path(__file__).resolve().parent
    for fx in (here.parent / "share" / "fixtures", here.parent / "tests" / "shred" / "fixtures"):
        if (fx / "MANIFEST.txt").is_file():
            break
    else:
        raise UsageError("bundled fixtures not found")
    key = (fx / "leader.bin").read_bytes()
    expected = {line.split("merkle_root=")[1] for line in (fx / "MANIFEST.txt").read_text().splitlines() if "merkle_root=" in line}
    files = sorted(fx.glob("data_*.bin")) + sorted(fx.glob("code_*.bin"))
    receipt, clean = verify(files, {1000: key})
    roots = {f["merkle_root"] for s in receipt["slots"] for f in s["fec_sets"]}
    ok = clean and receipt["totals"]["verified"] == 64 and roots == expected
    print(json.dumps({"self_test": "passed" if ok else "failed", "verified": receipt["totals"]["verified"],
                      "merkle_root": sorted(roots), "expected_root": sorted(expected), "tool": receipt["tool"]}, indent=2))
    return 0 if ok else 1


def main(argv=None):
    ap = argparse.ArgumentParser(prog=TOOL, description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("captures", nargs="*", metavar="CAPTURE", help="raw shred file, directory of them, or pcap")
    ap.add_argument("--leader-schedule", metavar="JSON", help="trusted leader schedule (see formats above)")
    ap.add_argument("--epoch-first-slot", type=int, help="first slot of the epoch, for an RPC getLeaderSchedule map")
    ap.add_argument("--first-slot", type=int, help="slot of the first entry, for an RPC getSlotLeaders list")
    ap.add_argument("--port", type=int, action="append", default=[], help="pcap only: keep UDP to this port (repeatable)")
    ap.add_argument("--expected-shred-version", type=int, help="reject shreds whose version field differs")
    ap.add_argument("--glob", default="*", help="directories only: file pattern to read (default: every file)")
    ap.add_argument("--per-shred", action="store_true", help="include one entry per shred in the receipt")
    ap.add_argument("--pretty", action="store_true", help="indent the JSON")
    ap.add_argument("--self-test", action="store_true", help="verify the bundled Agave fixtures and exit")
    args = ap.parse_args(argv)
    try:
        if args.self_test:
            return self_test()
        if not args.captures or not args.leader_schedule:
            ap.error("give --leader-schedule and at least one CAPTURE (or --self-test)")
        if args.expected_shred_version is not None and not 0 <= args.expected_shred_version < 65536:
            ap.error("--expected-shred-version must be 0..65535")
        if any(not 0 < p < 65536 for p in args.port):
            ap.error("--port must be 1..65535")
        if not Path(single.BACKEND).is_file():
            raise UsageError(f"verification backend not found at {single.BACKEND}; run scripts/build_shred_receipt.sh")
        schedule, desc = load_schedule(args.leader_schedule, args.epoch_first_slot, args.first_slot)
        receipt, clean = verify(args.captures, schedule, args.port, args.expected_shred_version, args.per_shred, args.glob)
        receipt["inputs"]["leader_schedule"] = desc
    except UsageError as exc:
        print(f"{TOOL}: {exc}", file=sys.stderr)
        return 2
    except (OSError, ValueError, struct.error, subprocess.SubprocessError) as exc:
        print(f"{TOOL}: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(receipt, indent=2 if args.pretty else None, separators=None if args.pretty else (",", ":")))
    return 0 if clean else 1


if __name__ == "__main__":
    sys.exit(main())
