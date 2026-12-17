"""Use the checked-in Agave 4.4.2 bytes as an independent parity oracle."""
import hashlib
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from shred_replay_fixture import reassemble

FIXTURE = Path(__file__).with_name("fixtures")
DATA = [(FIXTURE / f"data_{i:02}.bin").read_bytes() for i in range(32)]
CODE = [(FIXTURE / f"code_{i:02}.bin").read_bytes() for i in range(32)]
EXPECTED = bytes(i * 7 % 251 for i in range(3000))
PINS = dict(slot=1000, leader=(FIXTURE / "leader.bin").read_bytes(),
            expected_root=bytes.fromhex("2691da436001072daf6b5b881c33840044b424dddd2cdda2762cc60a0739a615"),
            expected_digest=hashlib.sha256(EXPECTED).digest())


class ReplayFixture(unittest.TestCase):
    def test_full_set(self):
        self.assertEqual(reassemble(DATA + CODE, **PINS), EXPECTED)

    def test_all_data_shreds_missing(self):
        self.assertEqual(reassemble(CODE, **PINS), EXPECTED)

    def test_reorder_and_drop(self):
        shards = DATA + CODE
        random.Random(1000).shuffle(shards)
        self.assertEqual(reassemble(shards[:32], **PINS), EXPECTED)

    def test_too_many_missing(self):
        with self.assertRaisesRegex(ValueError, "not enough"):
            reassemble(CODE[:31], **PINS)

    def test_duplicate(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            reassemble(DATA[:-1] + DATA[:1], **PINS)

    def test_corrupted_input(self):
        bad = bytearray(CODE[0])
        bad[190] ^= 1
        with self.assertRaisesRegex(ValueError, "leader or root"):
            reassemble([bytes(bad)] + CODE[1:], **PINS)

    def test_wrong_source_pin(self):
        with self.assertRaisesRegex(ValueError, "fixture digest"):
            reassemble(DATA, **(PINS | {"expected_digest": bytes(32)}))

    def test_wrong_root_pin(self):
        with self.assertRaisesRegex(ValueError, "leader or root"):
            reassemble(DATA, **(PINS | {"expected_root": bytes(32)}))


if __name__ == "__main__":
    unittest.main()
