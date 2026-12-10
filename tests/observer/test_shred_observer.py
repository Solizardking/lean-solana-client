import contextlib
import io
import json
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import shred_observer as obs


class ObserverTest(unittest.TestCase):
    def setUp(self):
        self.packet = (obs.FIXTURES / "data_00.bin").read_bytes()
        self.source, self.version, self.leaders = obs.fixture_config()
        self.slot = next(iter(self.leaders))

    def test_report_modes_without_backend_or_feed(self):
        for args, expected in [([], "no_feed_configured"),
                               (["--fixture"], "verifier_unavailable"),
                               (["--loopback-udp", "12345"], "leader_map_missing")]:
            with patch.object(sys, "argv", ["observer", *args]), patch.object(obs, "ROOT", Path("/nonexistent")):
                output = io.StringIO()
                with contextlib.redirect_stdout(output):
                    code = obs.main()
                report = json.loads(output.getvalue())
                self.assertEqual((code, report["status"]), (1, expected))
                self.assertIsNone(report["max_verified_slot"])

    def test_leader_map_and_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "leaders.json"
            path.write_text(json.dumps({"source": self.source, "version": self.version,
                                       "leaders": self.leaders}))
            self.assertEqual(obs.read_config(path), (self.source, self.version, self.leaders))
            path.write_text('{"source":"a","version":1,"leaders":{"1":"a","1":"b"}}')
            with self.assertRaises(ValueError):
                obs.read_config(path)
            path.write_text('{"version":1}' + " " * obs.MAX_MAP)
            with self.assertRaises(ValueError):
                obs.read_config(path)
            path.write_bytes(self.packet.hex().encode() + b"\nBAD\n" + b"0" * (obs.MAX_LINE + 1))
            packets = obs.replay_packets(path)
            self.assertEqual([next(packets), next(packets), next(packets)], [self.packet, b"", b""])
            with self.assertRaises(ValueError):
                next(packets)

    def test_bounds_and_independent_leader_selection(self):
        wrong = bytearray(self.packet)
        wrong[77] ^= 1
        unknown = bytearray(self.packet)
        unknown[65] ^= 1
        counts, state = obs.collections.Counter(), {}
        with patch.object(obs, "verify", return_value="verified") as verify:
            obs.observe((v for v in [self.packet, b"bad", wrong, unknown, self.packet]),
                        version=self.version, leaders=self.leaders, deadline=time.monotonic() + 3,
                        max_packets=4, verify_timeout=2, counts=counts, state=state)
        self.assertEqual(counts, dict(received=4, verified=1, malformed=1, wrong_version=1, unknown_leader=1))
        self.assertEqual(state["max_verified"], self.slot)
        self.assertEqual(verify.call_args.args[:3], (self.packet, self.slot, self.leaders[self.slot]))

    def test_receipt_contract_fails_closed(self):
        verified = dict(schema="lsc.shred-receipt.v1", status="verified", reason=None,
                        slot=str(self.slot), merkle_root="b" * 64)
        for rc, body, expected in [
            (0, verified, "verified"),
            (0, {**verified, "slot": "0"}, "verifier_error"),
            (0, {**verified, "status": "rejected"}, "verifier_error"),
            (2, verified, "verifier_error"),
            (1, {**verified, "status": "rejected"}, "rejected"),
        ]:
            with patch.object(obs.subprocess, "run", return_value=subprocess.CompletedProcess(
                [], rc, json.dumps(body).encode()
            )):
                self.assertEqual(obs.verify(self.packet, self.slot, self.leaders[self.slot], 2), expected)
        with patch.object(obs.subprocess, "run", side_effect=subprocess.TimeoutExpired("verifier", 1)):
            self.assertEqual(obs.verify(self.packet, self.slot, self.leaders[self.slot], 1), "verifier_error")

    def test_oversize_udp_is_not_accepted_as_prefix(self):
        from unittest.mock import MagicMock
        # A malicious sender cannot turn an oversize datagram into a valid prefix.
        sock = MagicMock()
        sock.__enter__.return_value = sock
        sock.recv.return_value = b"x" * (obs.MAX_SHRED + 1)
        with patch.object(socket, "socket", return_value=sock):
            packets = obs.udp_packets(18765, time.monotonic() + 5)
            self.assertEqual(len(next(packets)), obs.MAX_SHRED + 1)
            sock.bind.assert_called_once_with(("127.0.0.1", 18765))
            sock.recv.assert_called_once_with(obs.MAX_SHRED + 1)
            packets.close()


if __name__ == "__main__":
    unittest.main()
