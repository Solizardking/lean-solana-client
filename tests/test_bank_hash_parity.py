"""Exercise the standalone checker through its command-line entry point."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CHECKER = Path(__file__).resolve().parents[1] / "scripts" / "check_bank_hash_parity.py"
# Synthetic 32-byte base58 values, not actual Solana or Clawd Chain evidence.
HASH = "1" * 31 + "2"
OTHER_HASH = "1" * 31 + "3"


def transcript(implementation, marker):
    return {
        "schema": "lsc.bank-hash.v1",
        "inputs": {
            "cluster": "synthetic", "genesis_hash": HASH,
            "anchor_slot": 9, "anchor_bank_hash": HASH, "first_slot": 10, "last_slot": 12,
            "ledger_sha256": "a" * 64, "snapshot_sha256": "b" * 64, "feature_set_sha256": "c" * 64,
        },
        "producer": {
            "implementation": implementation, "source_revision": marker * 40,
            "binary_sha256": marker * 64, "raw_capture_sha256": marker * 63 + "f",
        },
        "slots": [
            {"slot": 10, "status": "frozen", "bank_hash": HASH},
            {"slot": 11, "status": "skipped"},
            {"slot": 12, "status": "frozen", "bank_hash": OTHER_HASH},
        ],
    }


class TestParity(unittest.TestCase):
    def setUp(self):
        self.candidate = transcript("candidate", "1")
        self.reference = transcript("reference", "2")

    def run_checker(self, expected=None, *, candidate_sha=None, candidate_bytes=None):
        with tempfile.TemporaryDirectory() as directory:
            candidate, reference = (Path(directory) / name for name in ("candidate.json", "reference.json"))
            left = json.dumps(self.candidate).encode() if candidate_bytes is None else candidate_bytes
            right = json.dumps(self.reference).encode()
            candidate.write_bytes(left)
            reference.write_bytes(right)
            proc = subprocess.run(
                [sys.executable, str(CHECKER), str(candidate), str(reference),
                 "--candidate-sha256", candidate_sha or hashlib.sha256(left).hexdigest(),
                 "--reference-sha256", hashlib.sha256(right).hexdigest()],
                text=True, capture_output=True, check=False, timeout=10,
            )
        self.assertEqual(proc.returncode, 0 if expected is None else 1, proc.stdout + proc.stderr)
        self.assertEqual(proc.stderr, "")
        result = json.loads(proc.stdout)
        if expected is not None:
            self.assertEqual(result["result"], "failed")
            self.assertIn(expected, result["reason"])
        return result

    def test_parity_with_explicit_skip(self):
        result = self.run_checker()
        self.assertEqual(result["result"], "transcript-parity")
        self.assertEqual((result["frozen"], result["skipped"]), (2, 1))

    def test_unpinned_bytes(self):
        self.run_checker("SHA-256 mismatch", candidate_sha="f" * 64)

    def test_conflicting_inputs(self):
        for field, different in (
            ("cluster", "other"), ("genesis_hash", OTHER_HASH), ("anchor_bank_hash", OTHER_HASH),
            ("ledger_sha256", "d" * 64), ("snapshot_sha256", "d" * 64), ("feature_set_sha256", "d" * 64),
        ):
            with self.subTest(field=field):
                self.reference["inputs"] = self.candidate["inputs"] | {field: different}
                self.run_checker(f"input mismatch: {field}")

    def test_mismatched_slot_range_even_with_matching_overlap(self):
        self.reference["inputs"]["last_slot"] = 11
        self.reference["slots"].pop()
        self.run_checker("input mismatch: last_slot")

    def test_gap_in_both_transcripts_not_a_match(self):
        self.candidate["slots"].pop(1)
        self.reference["slots"].pop(1)
        self.run_checker("missing or extra slot rows")

    def test_duplicate_and_out_of_order_slots(self):
        original = copy.deepcopy(self.candidate["slots"])
        self.candidate["slots"][1]["slot"] = 10
        self.run_checker("expected slot 11")
        self.candidate["slots"] = original[::-1]
        self.run_checker("expected slot 10")

    def test_skipped_vs_frozen(self):
        self.candidate["slots"][1] = {"slot": 11, "status": "frozen", "bank_hash": HASH}
        self.run_checker("slot outcome mismatch at 11")

    def test_mismatched_bank_hash(self):
        self.candidate["slots"][2]["bank_hash"] = HASH
        self.run_checker("bank hash mismatch at 12")

    def test_bad_base58_hash_and_boolean_slot(self):
        self.candidate["slots"][0]["bank_hash"] = "X" * 44
        self.run_checker("invalid bank hash")
        self.candidate["slots"][0]["slot"] = True
        self.run_checker("expected slot 10")

    def test_reference_must_be_independent(self):
        left = self.candidate["producer"]
        for field in left:
            with self.subTest(field=field):
                right = self.reference["producer"].copy()
                self.reference["producer"][field] = left[field]
                self.run_checker(f"distinct {field}")
                self.reference["producer"] = right

    def test_no_frozen_banks(self):
        self.candidate["slots"] = [{"slot": i, "status": "skipped"} for i in range(10, 13)]
        self.run_checker("no frozen banks")

    def test_duplicate_json_keys(self):
        raw = json.dumps(self.candidate).replace('"schema":', '"schema": null, "schema":').encode()
        self.run_checker("duplicate JSON key", candidate_bytes=raw)

    def test_does_not_accept_rpc_blockhash_field(self):
        row = self.candidate["slots"][0]
        row["blockhash"] = row.pop("bank_hash")
        self.run_checker("invalid candidate frozen slot 10 fields")


if __name__ == "__main__":
    unittest.main()
