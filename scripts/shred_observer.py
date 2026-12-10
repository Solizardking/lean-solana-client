#!/usr/bin/env python3
"""Bounded, non-voting shred observation. No gossip, repair, RPC or signing."""
import argparse
import collections
import json
from pathlib import Path
import re
import socket
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests/shred/fixtures"
MAX_SHRED = 1232
MAX_MAP = 1_048_576
MAX_LINE = MAX_SHRED * 2 + 32
U64 = 2**64 - 1


def slot_number(value):
    if not isinstance(value, str) or not re.fullmatch(r"0|[1-9][0-9]{0,19}", value):
        raise ValueError("invalid slot")
    number = int(value)
    if number > U64:
        raise ValueError("slot out of range")
    return number


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key")
        result[key] = value
    return result


def read_config(path):
    with path.open("rb") as source:
        raw = source.read(MAX_MAP + 1)
    if len(raw) > MAX_MAP:
        raise ValueError("leader configuration exceeds 1 MiB")
    config = json.loads(raw, object_pairs_hook=no_duplicate_keys)
    if not isinstance(config, dict) or set(config) != {"source", "version", "leaders"}:
        raise ValueError("config requires source, version and leaders")
    source, version, leaders = (config[k] for k in ("source", "version", "leaders"))
    if not isinstance(source, str) or not re.fullmatch(r"[A-Za-z0-9_.-]{1,64}", source):
        raise ValueError("source must be a short non-secret identifier")
    if type(version) is not int or not 0 <= version <= 65535:
        raise ValueError("invalid shred version")
    if not isinstance(leaders, dict) or not 0 < len(leaders) <= 10000:
        raise ValueError("leaders must contain 1–10000 slot entries")
    result = {}
    for key, leader in leaders.items():
        if not isinstance(leader, str) or not re.fullmatch(r"[0-9a-f]{64}", leader):
            raise ValueError("leader must be 64 lowercase hex digits")
        result[slot_number(key)] = leader
    return source, version, result


def fixture_config():
    exemplar = (FIXTURES / "data_00.bin").read_bytes()
    return ("agave-generated-fixture", int.from_bytes(exemplar[77:79], "little"),
            {int.from_bytes(exemplar[65:73], "little"): (FIXTURES / "leader.bin").read_bytes().hex()})


def fixture_packets():
    for line in (FIXTURES / "MANIFEST.txt").read_text().splitlines():
        if line.strip():
            # Paths are fixed by the repository's own fixture manifest.
            packet = FIXTURES / line.split()[0]
            with packet.open("rb") as source:
                yield source.read(MAX_SHRED + 1)


def replay_packets(path):
    # Hex-only binary lines: a bounded failed line invalidates remaining input
    # rather than reading an unbounded malformed line to find its terminator.
    if not path.is_file():
        raise ValueError("replay must be a regular file")
    with path.open("rb") as source:
        while line := source.readline(MAX_LINE + 1):
            if len(line) > MAX_LINE:
                yield b""
                raise ValueError("replay line exceeds size limit")
            line = line.rstrip(b"\r\n")
            if len(line) > MAX_SHRED * 2 or not re.fullmatch(rb"[0-9a-fA-F]+", line):
                yield b""
                continue
            try:
                yield bytes.fromhex(line.decode("ascii"))
            except ValueError:
                yield b""


def udp_packets(port, deadline):
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sock:
        sock.bind(("127.0.0.1", port))
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return
            sock.settimeout(remaining)
            try:
                yield sock.recv(MAX_SHRED + 1)
            except socket.timeout:
                return


def verify(packet, slot, leader, timeout):
    try:
        proc = subprocess.run(
            [sys.executable, "-I", str(ROOT / "scripts/shred_receipt.py"),
             "--leader-slot", str(slot), "--leader-pubkey", leader, "-"],
            input=packet, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=timeout,
        )
        if proc.returncode not in (0, 1) or len(proc.stdout) > 16384:
            return "verifier_error"
        receipt = json.loads(proc.stdout)
        if not isinstance(receipt, dict) or receipt.get("schema") != "lsc.shred-receipt.v1":
            return "verifier_error"
        if proc.returncode == 1 and receipt.get("status") == "rejected":
            return "rejected"
        root = receipt.get("merkle_root")
        if (proc.returncode == 0 and receipt.get("status") == "verified"
                and receipt.get("reason") is None and receipt.get("slot") == str(slot)
                and isinstance(root, str) and re.fullmatch(r"[0-9a-f]{64}", root)):
            return "verified"
    except (OSError, ValueError, subprocess.TimeoutExpired, RecursionError):
        pass
    return "verifier_error"


def observe(packets, *, leaders, version, deadline, max_packets, verify_timeout, counts, state):
    try:
        for packet in packets:
            counts["received"] += 1
            if not 83 <= len(packet) <= MAX_SHRED:
                counts["malformed"] += 1
            elif int.from_bytes(packet[77:79], "little") != version:
                counts["wrong_version"] += 1
            else:
                slot = int.from_bytes(packet[65:73], "little")
                if slot not in leaders:
                    counts["unknown_leader"] += 1
                else:
                    left = deadline - time.monotonic()
                    if left <= 0:
                        counts["deadline_dropped"] += 1
                        return
                    result = verify(packet, slot, leaders[slot], min(verify_timeout, left))
                    counts[result] += 1
                    if result == "verified":
                        state["max_verified"] = max(state.get("max_verified", slot), slot)
                        state["verified_at"] = time.monotonic()
                    if result == "verifier_error":
                        return
            if counts["received"] >= max_packets or time.monotonic() >= deadline:
                return
    finally:
        packets.close()


def ranged(minimum, maximum):
    def parse(value):
        number = int(value)
        if not minimum <= number <= maximum:
            raise argparse.ArgumentTypeError(f"must be in [{minimum}, {maximum}]")
        return number
    return parse


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--fixture", action="store_true", help="use generated Agave fixture, not live")
    modes.add_argument("--replay", type=Path, help="regular text file with one hex datagram per line")
    modes.add_argument("--loopback-udp", type=ranged(1024, 65535), help="local relay port")
    parser.add_argument("--leaders", type=Path, help="operator-pinned leader map for non-fixture modes")
    parser.add_argument("--seconds", type=ranged(1, 600), default=15, help="bounded observation window")
    parser.add_argument("--max-packets", type=ranged(1, 10000), default=512)
    parser.add_argument("--verify-timeout", type=ranged(1, 30), default=2)
    parser.add_argument("--reference-slot", type=slot_number, help="recent independently observed slot")
    parser.add_argument("--max-slot-lag", type=ranged(0, 10000), default=32)
    parser.add_argument("--max-idle", type=ranged(1, 600), default=5, help="maximum seconds since a verified shred")
    args = parser.parse_args()
    if args.fixture and (args.leaders or args.reference_slot is not None):
        parser.error("fixture mode uses its own pinned fixture key and no live reference")
    if args.reference_slot is not None and args.loopback_udp is None:
        parser.error("--reference-slot is only meaningful for loopback UDP")
    mode = "fixture" if args.fixture else "replay" if args.replay else "relay" if args.loopback_udp else "none"
    counts = collections.Counter({name: 0 for name in (
        "received", "malformed", "wrong_version", "unknown_leader", "rejected", "verified",
        "verifier_error", "deadline_dropped")})
    state, source, error = {}, None, None
    started = time.monotonic()
    deadline = started + args.seconds
    if mode == "none":
        status = "no_feed_configured"
    elif not args.fixture and (not args.leaders or not args.leaders.is_file()):
        status = "leader_map_missing"
    elif args.replay and not args.replay.is_file():
        status = "replay_missing"
    elif not (ROOT / "scripts/shred_receipt.py").is_file() or not (ROOT / "out/shred_receipt_backend").is_file():
        status = "verifier_unavailable"
    else:
        try:
            source, version, leaders = fixture_config() if args.fixture else read_config(args.leaders)
        except (OSError, ValueError, RecursionError) as exc:
            # Avoid reflecting file paths, credentials, or untrusted feed data.
            status, error = "invalid_leader_map", type(exc).__name__
        else:
            packets = (fixture_packets() if args.fixture else replay_packets(args.replay)
                       if args.replay else udp_packets(args.loopback_udp, deadline))
            try:
                observe(packets, leaders=leaders, version=version, deadline=deadline,
                        max_packets=args.max_packets, verify_timeout=args.verify_timeout,
                        counts=counts, state=state)
            except (OSError, ValueError) as exc:
                status, error = "input_error", type(exc).__name__
            else:
                if counts["verifier_error"]:
                    status = "verifier_error"
                elif not counts["received"]:
                    status = "no_packets"
                elif not counts["verified"]:
                    status = "no_verified_shreds"
                elif counts["verified"] != counts["received"]:
                    status = "mixed_results"
                else:
                    status = {"fixture": "fixture_verified", "replay": "replay_verified",
                              "relay": "relay_verified"}[mode]
    highest = state.get("max_verified")
    age = round(time.monotonic() - state["verified_at"], 3) if "verified_at" in state else None
    lag = args.reference_slot - highest if args.reference_slot is not None and highest is not None else None
    if status == "relay_verified":
        if lag is None:
            status = "reference_slot_missing"
        elif lag < 0:
            status = "reference_behind_observed"
        elif lag > args.max_slot_lag or age > args.max_idle:
            status = "relay_stale"
    print(json.dumps({
        "schema": "lsc.shadow-shred-observation.v1", "mode": mode, "status": status,
        "leader_map_source": source, "counts": dict(counts),
        "max_verified_slot": str(highest) if highest is not None else None,
        "reference_slot": str(args.reference_slot) if args.reference_slot is not None else None,
        "reference_minus_verified_slots": lag, "last_verified_age_seconds": age,
        "observation_seconds": round(time.monotonic() - started, 3),
        "reached_packet_limit": counts["received"] == args.max_packets, "error_type": error,
    }, sort_keys=True))
    return 0 if status in {"fixture_verified", "replay_verified", "relay_verified"} else 1


if __name__ == "__main__":
    sys.exit(main())
