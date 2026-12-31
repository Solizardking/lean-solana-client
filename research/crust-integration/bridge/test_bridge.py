"""Unit, boundary, negative-control, and mutation tests for the Crust Lean Client bridge."""
from __future__ import annotations

import copy
import json
import os
import tempfile
import unittest
from pathlib import Path

from . import client_cli
from .evidence_schema import EvidenceValidationError, SCHEMA_VERSION, validate_evidence
from .native_abi import (
    ABI_ERR_BAD_LENGTH,
    ABI_ERR_BAD_MAGIC,
    ABI_ERR_BAD_VERSION,
    ABI_ERR_DOMAIN_OR_OVERFLOW,
    ABI_ERR_UNSUPPORTED_OP,
    ABI_OK,
    OP_AGREES,
    OP_COMPLETE,
    OP_REMAINING,
    build_abi_host,
    call_abi,
    encode_request,
)

U64_MAX = (1 << 64) - 1


def _sample_evidence() -> dict:
    return {
        "schema": SCHEMA_VERSION,
        "network": "localnet",
        "genesis": "",
        "anchor": {"slot": 72, "bank_hash": "", "authentication": "locally_replayed"},
        "inputs": {"ledger_sha256": "a" * 64, "snapshot_sha256": "b" * 64, "feature_set_sha256": ""},
        "producer": {"implementation": "test", "source_revision": "rev", "binary_sha256": "c" * 64, "toolchain": "py"},
        "reference": {"implementation": "agave", "source_revision": "4.5.2", "binary_sha256": ""},
        "coverage": {"slots": 68, "transactions": 168, "same": 168, "different": 0, "unsupported": 0, "blocked": 0},
        "state": {"modeled_accounts": 30, "whole_bank_hash_verified": False},
        "proof": {"kernel": "Lean 4.36.0", "statements": [], "axioms": ["propext"], "unknown": 0},
        "consensus": {"authentic_stake_set": False, "certificate_verified": False, "voting_qualified": False},
        "runtime": {"architecture": "x86_64", "cold_ms": 10.0, "p95_ms": 12.0, "peak_rss": None},
        "limits": ["bounded localnet fixture"],
        "independent_replay": True,
        "replay_commands": ["echo replay"],
    }


class EvidenceSchemaTests(unittest.TestCase):
    def test_valid_evidence_passes(self):
        validate_evidence(_sample_evidence())

    def test_rejects_silent_voting_elevation(self):
        doc = _sample_evidence()
        doc["consensus"]["voting_qualified"] = True
        with self.assertRaises(EvidenceValidationError):
            validate_evidence(doc)

    def test_rejects_whole_bank_hash_without_authenticated_anchor(self):
        doc = _sample_evidence()
        doc["state"]["whole_bank_hash_verified"] = True
        doc["anchor"]["authentication"] = "trusted_rpc"
        with self.assertRaises(EvidenceValidationError):
            validate_evidence(doc)

    def test_rejects_unknown_layer_status(self):
        doc = _sample_evidence()
        doc["layer_statuses"] = {"shreds": "probably_fine"}
        with self.assertRaises(EvidenceValidationError):
            validate_evidence(doc)


class NativeAbiHostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory(prefix="crust-abi-test-")
        cls.bin_path = Path(cls._tmp.name) / "crust-lean-abi-host"
        cls.build = build_abi_host(cls.bin_path)

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    def test_deterministic_reproducible_build(self):
        bin2 = Path(self._tmp.name) / "crust-lean-abi-host-2"
        build2 = build_abi_host(bin2)
        self.assertEqual(self.build["sha256"], build2["sha256"])

    def test_held_out_u64_boundaries(self):
        vectors = [
            (OP_REMAINING, 0, 0, 0, 0),
            (OP_REMAINING, 10, 25, 0, 0),
            (OP_REMAINING, U64_MAX, 0, 0, U64_MAX),
            (OP_REMAINING, U64_MAX, U64_MAX - 7, 0, 7),
            (OP_COMPLETE, 0, 0, 0, 1),
            (OP_COMPLETE, U64_MAX, U64_MAX, 0, 1),
            (OP_COMPLETE, U64_MAX, U64_MAX - 1, 0, 0),
            (OP_AGREES, 0, 0, 0, 1),
            (OP_AGREES, U64_MAX, U64_MAX, 0, 1),
            (OP_AGREES, U64_MAX, U64_MAX - 42, 42, 1),
            (OP_AGREES, 100, 50, 49, 0),
        ]
        for op, a, b, c, want in vectors:
            rc, (magic, ver, status, val, _) = call_abi(self.bin_path, encode_request(op, a, b, c))
            self.assertEqual((rc, magic, ver, status, val), (0, b"CRST", 1, ABI_OK, want))

    def test_fail_closed_negative_controls(self):
        negatives = [
            (b"short", ABI_ERR_BAD_LENGTH),
            (encode_request(OP_REMAINING, 1, 1, 0) + b"X", ABI_ERR_BAD_LENGTH),
            (encode_request(OP_REMAINING, 1, 1, 0, magic=b"BAD!"), ABI_ERR_BAD_MAGIC),
            (encode_request(OP_REMAINING, 1, 1, 0, version=2), ABI_ERR_BAD_VERSION),
            (encode_request(42, 1, 1, 0), ABI_ERR_UNSUPPORTED_OP),
            (encode_request(OP_REMAINING, 1, 1, 9), ABI_ERR_DOMAIN_OR_OVERFLOW),
            (encode_request(OP_COMPLETE, 1, 1, 1), ABI_ERR_DOMAIN_OR_OVERFLOW),
            (encode_request(OP_AGREES, 0, U64_MAX, 1), ABI_ERR_DOMAIN_OR_OVERFLOW),
        ]
        for payload, want_status in negatives:
            rc, (_, _, status, _, _) = call_abi(self.bin_path, payload)
            self.assertEqual(rc, 2)
            self.assertEqual(status, want_status)


class ClientCliTests(unittest.TestCase):
    def test_inspect_and_compare_and_capabilities(self):
        with tempfile.TemporaryDirectory() as tmp:
            p1 = Path(tmp) / "a.json"
            p2 = Path(tmp) / "b.json"
            doc = _sample_evidence()
            p1.write_text(json.dumps(doc))
            p2.write_text(json.dumps(copy.deepcopy(doc)))
            self.assertEqual(client_cli.main(["inspect", str(p1)]), 0)
            self.assertEqual(client_cli.main(["compare", str(p1), str(p2)]), 0)
            self.assertEqual(client_cli.main(["capabilities"]), 0)
            self.assertEqual(client_cli.main(["verify"]), 0)

    def test_optional_live_crust_sdk_demo(self):
        crust_root = os.environ.get("CRUST_ROOT")
        if not crust_root:
            self.skipTest("CRUST_ROOT not set")
        from .sdk_demo import run_demo
        doc = run_demo(Path(crust_root))
        self.assertEqual(doc["demo_details"]["mismatches"], 0)
        self.assertEqual(doc["demo_details"]["negative_controls_passed"], doc["demo_details"]["negative_controls_total"])


if __name__ == "__main__":
    unittest.main()
