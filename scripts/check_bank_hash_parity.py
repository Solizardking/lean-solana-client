#!/usr/bin/env python3
"""Compare pinned, normalized bank-hash transcripts without network access."""
import argparse
import hashlib
import json
from pathlib import Path
import re

MAX_BYTES = 16 * 1024 * 1024
MAX_SLOTS = 100_000
U64_MAX = 2**64 - 1
HEX32 = re.compile(r"[0-9a-f]{64}")
REVISION = re.compile(r"(?:[0-9a-f]{40}|[0-9a-f]{64})")
BASE58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
INPUT_FIELDS = {
    "cluster", "genesis_hash", "anchor_slot", "anchor_bank_hash",
    "first_slot", "last_slot", "ledger_sha256", "snapshot_sha256",
    "feature_set_sha256",
}
BUILD_FIELDS = {"implementation", "source_revision", "binary_sha256", "raw_capture_sha256"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fields(value, expected, label):
    require(type(value) is dict and value.keys() == expected, f"invalid {label} fields")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def reject_constant(_):
    raise ValueError("non-finite JSON value")


def hex_value(value, pattern=HEX32):
    return isinstance(value, str) and pattern.fullmatch(value) is not None and any(c != "0" for c in value)


def hash32(value):
    if not isinstance(value, str) or not 32 <= len(value) <= 44:
        return False
    acc = 0
    for character in value:
        digit = BASE58.find(character)
        if digit < 0:
            return False
        acc = acc * 58 + digit
    return len(value) - len(value.lstrip("1")) + (acc.bit_length() + 7) // 8 == 32


def slot_number(value):
    return type(value) is int and 0 <= value <= U64_MAX


def read_transcript(path, expected_sha, role):
    require(hex_value(expected_sha), f"{role}: invalid expected SHA-256")
    with path.open("rb") as stream:
        raw = stream.read(MAX_BYTES + 1)
    require(len(raw) <= MAX_BYTES, f"{role}: transcript too large")
    require(hashlib.sha256(raw).hexdigest() == expected_sha, f"{role}: transcript SHA-256 mismatch")
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object, parse_constant=reject_constant)
    fields(data, {"schema", "inputs", "producer", "slots"}, role)
    require(data["schema"] == "lsc.bank-hash.v1", f"{role}: unsupported schema")

    inputs = data["inputs"]
    fields(inputs, INPUT_FIELDS, f"{role} inputs")
    require(isinstance(inputs["cluster"], str) and re.fullmatch(r"[a-z][a-z0-9-]{0,63}", inputs["cluster"]),
            f"{role}: invalid cluster")
    for name in ("genesis_hash", "anchor_bank_hash"):
        require(hash32(inputs[name]), f"{role}: invalid {name}")
    for name in ("ledger_sha256", "snapshot_sha256", "feature_set_sha256"):
        require(hex_value(inputs[name]), f"{role}: invalid {name}")
    anchor, first, last = (inputs[k] for k in ("anchor_slot", "first_slot", "last_slot"))
    require(all(map(slot_number, (anchor, first, last))) and anchor + 1 == first <= last,
            f"{role}: invalid slot interval or anchor")
    count = last - first + 1
    require(count <= MAX_SLOTS, f"{role}: slot interval too large")

    producer = data["producer"]
    fields(producer, BUILD_FIELDS, f"{role} producer")
    require(isinstance(producer["implementation"], str)
            and re.fullmatch(r"[a-z][a-z0-9-]{0,63}", producer["implementation"]),
            f"{role}: invalid producer implementation")
    require(hex_value(producer["source_revision"], REVISION), f"{role}: invalid source_revision")
    for name in ("binary_sha256", "raw_capture_sha256"):
        require(hex_value(producer[name]), f"{role}: invalid {name}")

    rows = data["slots"]
    require(type(rows) is list and len(rows) == count, f"{role}: missing or extra slot rows")
    replayed = 0
    for expected_slot, row in enumerate(rows, first):
        require(type(row) is dict, f"{role}: invalid slot row at {expected_slot}")
        require(slot_number(row.get("slot")) and row["slot"] == expected_slot,
                f"{role}: expected slot {expected_slot} (rows must be complete and ordered)")
        state = row.get("status")
        if state == "frozen":
            fields(row, {"slot", "status", "bank_hash"}, f"{role} frozen slot {expected_slot}")
            require(hash32(row["bank_hash"]), f"{role}: invalid bank hash at slot {expected_slot}")
            replayed += 1
        else:
            require(state == "skipped", f"{role}: invalid status at slot {expected_slot}")
            fields(row, {"slot", "status"}, f"{role} skipped slot {expected_slot}")
    require(replayed > 0, f"{role}: no frozen banks; refusing vacuous comparison")
    return data, replayed


def compare(args):
    candidate, count = read_transcript(args.candidate, args.candidate_sha256, "candidate")
    reference, _ = read_transcript(args.reference, args.reference_sha256, "reference")
    for name in sorted(INPUT_FIELDS):
        require(candidate["inputs"][name] == reference["inputs"][name], f"input mismatch: {name}")
    # These are cross-checks on claims, not a proof of independent provenance.
    for name in sorted(BUILD_FIELDS):
        require(candidate["producer"][name] != reference["producer"][name],
                f"candidate and reference must have distinct {name}")
    for left, right in zip(candidate["slots"], reference["slots"]):
        require(left["status"] == right["status"], f"slot outcome mismatch at {left['slot']}")
        require(left.get("bank_hash") == right.get("bank_hash"), f"bank hash mismatch at {left['slot']}")
    inputs = candidate["inputs"]
    return {
        "result": "transcript-parity", "cluster": inputs["cluster"],
        "first_slot": inputs["first_slot"], "last_slot": inputs["last_slot"],
        "frozen": count, "skipped": len(candidate["slots"]) - count,
        "candidate_transcript_sha256": args.candidate_sha256,
        "reference_transcript_sha256": args.reference_sha256,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("candidate", "reference"):
        parser.add_argument(role, type=Path)
        parser.add_argument(f"--{role}-sha256", required=True)
    args = parser.parse_args()
    try:
        verdict = compare(args)
    except (OSError, ValueError, RecursionError) as exc:
        # Escape diagnostics before writing to terminal or automation logs.
        print(json.dumps({"result": "failed", "reason": str(exc)}, sort_keys=True))
        return 1
    print(json.dumps(verdict, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
