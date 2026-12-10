#!/usr/bin/env python3
"""Verify one raw Agave v4.4.2 Merkle shred against an explicitly trusted slot/key.

Read a regular file or use "-" for a single raw payload on stdin (close the
stream after the payload). The receipt verifies only the stated checks.
Exit codes: 0 verified, 1 rejected input, 2 usage or operational failure.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import struct
import subprocess
import sys


SCHEMA = "lsc.shred-receipt.v1"
MAX_PAYLOAD = 1228
def _backend_path():
    """LSC_SHRED_BACKEND, else the release layout (libexec/ next to lib/), else the checkout's out/."""
    env = os.environ.get("LSC_SHRED_BACKEND")
    if env:
        return Path(env)
    here = Path(__file__).resolve().parent
    release = here.parent / "libexec" / "shred_receipt_backend"
    return release if release.is_file() else here.parent / "out" / "shred_receipt_backend"


BACKEND = _backend_path()
RECORD = struct.Struct("<9Q32s")
REASONS = {
    1: "short_input",
    2: "wrong_payload_length",
    3: "unsupported_variant",
    4: "malformed_header",
    5: "slot_mismatch",
    6: "invalid_merkle_proof",
    7: "invalid_leader_signature",
    8: "oversize_input",
}
OUT_OF_SCOPE = [
    "leader_schedule_authenticity",
    "network_identity_or_expected_shred_version",
    "full_agave_shred_sanitization",
    "chained_root_linkage",
    "retransmitter_signature",
    "fec_recovery_and_slot_completeness",
    "transaction_execution_and_consensus",
]


def receipt_for(payload, slot, leader):
    result = {
        "schema": SCHEMA, "status": "rejected", "reason": None,
        "leader_slot": str(slot), "leader_pubkey_hex": leader.hex(),
        "slot": None, "merkle_root": None, "shred": None,
        "payload_length": None, "payload_sha256": None,
        "checks_passed": [], "not_checked": OUT_OF_SCOPE,
    }
    if len(payload) > MAX_PAYLOAD:
        result["reason"] = "oversize_input"
        return result
    result["payload_length"] = len(payload)
    result["payload_sha256"] = hashlib.sha256(payload).hexdigest()
    if len(payload) < 65:
        result["reason"] = "short_input"
        return result
    completed = subprocess.run(
        [str(BACKEND)], input=struct.pack("<Q", slot) + leader + payload,
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=10, check=True,
    )
    code, kind, observed, index, version, fec, proof, resigned, shard, root = (
        RECORD.unpack(completed.stdout)
    )
    if code not in (0, *REASONS):
        raise ValueError("verification backend failed")
    if code in (0, 5, 6, 7):
        if kind not in (1, 2) or resigned not in (0, 1) or ((code == 5) == (observed == slot)):
            raise ValueError("inconsistent verification result from backend")
        result["slot"] = str(observed)
        result["shred"] = {
            "kind": {1: "data", 2: "code"}[kind], "index": index,
            "version": version, "fec_set_index": fec, "proof_size": proof,
            "resigned": bool(resigned), "erasure_shard_index": shard,
        }
        result["checks_passed"].append("supported_header_and_exact_length")
    if code in (0, 6, 7):
        result["checks_passed"].append("caller_supplied_slot_match")
    if code in (0, 7):
        result["checks_passed"].append("merkle_root_reconstruction")
    if code == 0:
        result["checks_passed"].append("strict_ed25519_leader_signature")
        result.update(status="verified", merkle_root=root.hex())
    else:
        result["reason"] = REASONS[code]
    return result


def read_payload(path):
    if path == "-":
        return sys.stdin.buffer.read(MAX_PAYLOAD + 1)
    # O_NONBLOCK prevents accidentally waiting on a FIFO passed as a file.
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise ValueError("input path must be a regular file (or '-' for stdin)")
        return stream.read(MAX_PAYLOAD + 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--leader-slot", required=True, metavar="U64",
                        help="trusted slot in unsigned decimal")
    parser.add_argument("--leader-pubkey", required=True, metavar="HEX",
                        help="trusted public key as 64 hexadecimal characters")
    parser.add_argument("shred", metavar="PATH", help="single raw payload file, or '-' for stdin")
    args = parser.parse_args()
    if not re.fullmatch(r"[0-9]{1,20}", args.leader_slot) or int(args.leader_slot) >= 2**64:
        parser.error("--leader-slot must be an unsigned 64-bit decimal integer")
    if not re.fullmatch(r"[a-fA-F0-9]{64}", args.leader_pubkey):
        parser.error("--leader-pubkey must be exactly 64 hexadecimal characters")
    try:
        result = receipt_for(read_payload(args.shred), int(args.leader_slot),
                             bytes.fromhex(args.leader_pubkey))
    except FileNotFoundError as exc:
        detail = "run scripts/build_shred_receipt.sh first" if exc.filename == str(BACKEND) else "input file not found"
        print(f"shred_receipt: {detail}", file=sys.stderr)
        return 2
    except (OSError, ValueError, struct.error, subprocess.SubprocessError) as exc:
        print(f"shred_receipt: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(result, separators=(",", ":")))
    return 0 if result["status"] == "verified" else 1


if __name__ == "__main__":
    sys.exit(main())
