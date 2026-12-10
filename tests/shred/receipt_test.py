"""End-to-end receipt checks using Agave's committed fixtures.

Run 'bash scripts/build_shred_receipt.sh', then
'python3 tests/shred/receipt_test.py' from the checkout.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import unittest


ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "tests" / "shred" / "fixtures"
CLI = ROOT / "scripts" / "shred_receipt.py"
LEADER = (FIXTURES / "leader.bin").read_bytes()
DATA = (FIXTURES / "data_00.bin").read_bytes()


class ShredReceiptTest(unittest.TestCase):
    def invoke(self, payload=None, *, leader=LEADER.hex(), slot="1000", path="-"):
        return subprocess.run(
            [sys.executable, str(CLI), "--leader-slot", slot, "--leader-pubkey",
             leader, str(path)],
            input=payload or b"", capture_output=True, timeout=15, check=False,
        )

    def checked(self, response, code, reason=None):
        self.assertEqual(response.returncode, code, response.stderr.decode())
        result = json.loads(response.stdout)
        self.assertEqual(result["schema"], "lsc.shred-receipt.v1")
        self.assertEqual(result["status"], "verified" if code == 0 else "rejected")
        self.assertEqual(result["reason"], reason)
        if code:
            self.assertIsNone(result["merkle_root"])
        return result

    def test_all_agave_fixtures(self):
        entries = (FIXTURES / "MANIFEST.txt").read_text().splitlines()
        self.assertEqual(len(entries), 64)
        for line in entries:
            name, *pairs = line.split()
            m = dict(pair.split("=") for pair in pairs)
            with self.subTest(name=name):
                path = FIXTURES / name
                result = self.checked(self.invoke(path=path), 0)
                self.assertEqual(result["slot"], "1000")
                self.assertEqual(result["leader_slot"], "1000")
                self.assertEqual(result["leader_pubkey_hex"], LEADER.hex())
                self.assertEqual(result["merkle_root"], m["merkle_root"])
                self.assertEqual(result["payload_sha256"], hashlib.sha256(path.read_bytes()).hexdigest())
                self.assertEqual(result["payload_length"], int(m["len"]))
                self.assertEqual(result["shred"]["kind"], m["kind"])
                self.assertEqual(result["shred"]["index"], int(m["index"]))
                self.assertEqual(result["shred"]["fec_set_index"], int(m["fec_set_index"]))
                self.assertEqual(result["shred"]["version"], 50093)
                self.assertTrue(result["shred"]["resigned"])
                self.assertEqual(result["shred"]["proof_size"], 6)

    def test_wrong_slot(self):
        result = self.checked(self.invoke(DATA, slot="1001"), 1, "slot_mismatch")
        self.assertEqual(result["slot"], "1000")
        self.assertEqual(result["leader_slot"], "1001")
        self.assertNotIn("caller_supplied_slot_match", result["checks_passed"])

    def test_wrong_leader(self):
        wrong = bytes([LEADER[0] ^ 1]) + LEADER[1:]
        self.checked(self.invoke(DATA, leader=wrong.hex()), 1, "invalid_leader_signature")

    def test_bounded_exact_length(self):
        for payload, reason in [(b"", "short_input"), (DATA[:64], "short_input"),
                                (DATA[:-1], "wrong_payload_length"),
                                (DATA + b"\0", "wrong_payload_length"),
                                (DATA * 3, "oversize_input")]:
            with self.subTest(length=len(payload)):
                self.checked(self.invoke(payload), 1, reason)

    def test_legacy_variant(self):
        payload = DATA[:64] + b"\xa5" + DATA[65:]
        self.checked(self.invoke(payload), 1, "unsupported_variant")

    def test_header_and_proof_rejection(self):
        payload = bytearray(DATA)
        payload[86:88] = b"\0\0"
        self.checked(self.invoke(payload), 1, "malformed_header")
        payload = bytearray(DATA)
        payload[73:77] = (64).to_bytes(4, "little")  # shard index won't fit six proof levels
        self.checked(self.invoke(payload), 1, "invalid_merkle_proof")

    def test_signed_bytes_modified(self):
        for i in [0, 188, 1000, 1019]:
            with self.subTest(offset=i):
                payload = bytearray(DATA)
                payload[i] ^= 1
                self.checked(self.invoke(payload), 1, "invalid_leader_signature")

    def test_retransmitter_is_explicitly_not_checked(self):
        payload = bytearray(DATA)
        payload[1150] ^= 1
        original = self.checked(self.invoke(DATA), 0)
        modified = self.checked(self.invoke(payload), 0)
        self.assertEqual(original["merkle_root"], modified["merkle_root"])
        self.assertNotEqual(original["payload_sha256"], modified["payload_sha256"])
        self.assertIn("retransmitter_signature", modified["not_checked"])

    def test_invalid_arguments(self):
        for kwargs in [{"leader": "0" * 63}, {"slot": "-1"}, {"slot": str(2**64)}]:
            with self.subTest(kwargs=kwargs):
                self.assertEqual(self.invoke(DATA, **kwargs).returncode, 2)
        self.assertEqual(self.invoke(path=FIXTURES).returncode, 2)
        self.assertEqual(self.invoke(path=FIXTURES / "missing.bin").returncode, 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
