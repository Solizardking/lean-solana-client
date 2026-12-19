"""Read-only CLI lookup tests. No network and no Rust binary required."""
import base64
import contextlib
import io
import json
import unittest
from unittest.mock import patch
import pq_verify_intent as v
from pq_registry import b58encode, derive_record_pda

class LookupTest(unittest.TestCase):
    def setUp(self):
        self.authority = b58encode(bytes([4]) * 32)
        self.pda = derive_record_pda(self.authority, v.PROGRAM)[0]
        record = bytearray(120)
        record[:10] = b"CLWDPQKR\x01\x01"
        record[16:48] = bytes([4]) * 32
        record[48:80] = bytes([5]) * 32
        record[80] = 32
        self.response = dict(context=dict(slot=12), value=dict(
            owner=v.PROGRAM, executable=False,
            data=[base64.b64encode(record).decode(), "base64"]))
        self.genesis = v.GENESIS
        self.calls = []

    def query(self, method, params):
        self.calls.append(method)
        if method == "getGenesisHash":
            self.assertEqual(params, [])
            return self.genesis
        self.assertEqual(method, "getAccountInfo")
        self.assertEqual(params, [self.pda, dict(encoding="base64", commitment="finalized")])
        return self.response

    def test_lookup_reports_signature_not_checked(self):
        with patch.object(v.subprocess, "run") as host:
            result = v.inspect_record(self.authority, self.query)
        host.assert_not_called()
        self.assertEqual(self.calls, ["getGenesisHash", "getAccountInfo"])
        self.assertTrue(result["registry_record_checked"])
        self.assertIsNone(result["signature_valid"])
        self.assertEqual(result["record"]["authority"], self.authority)
        self.assertFalse(result["nonce_consumed"])
        self.assertFalse(result["action_executed"])

    def test_rejects_wrong_cluster(self):
        self.genesis = "wrong"
        with self.assertRaisesRegex(ValueError, "genesis"):
            v.inspect_record(self.authority, self.query)
        self.assertEqual(self.calls, ["getGenesisHash"])

    def test_rejects_missing_record(self):
        self.response["value"] = None
        with self.assertRaisesRegex(ValueError, "no finalized"):
            v.inspect_record(self.authority, self.query)

    def test_rejects_wrong_owner(self):
        self.response["value"]["owner"] = self.authority
        with self.assertRaisesRegex(ValueError, "wrong owner"):
            v.inspect_record(self.authority, self.query)

    def test_cli_lookup_and_conflicting_args(self):
        argv = ["pq_verify_intent.py", "--lookup-only", "--authority", self.authority]
        stdout = io.StringIO()
        with patch.object(v.sys, "argv", argv), patch.object(v, "inspect_record") as inspect, contextlib.redirect_stdout(stdout):
            inspect.return_value = {"registry_record_checked": True, "signature_valid": None}
            self.assertEqual(v.main(), 0)
        inspect.assert_called_once_with(self.authority)
        self.assertIsNone(json.loads(stdout.getvalue())["signature_valid"])
        with patch.object(v.sys, "argv", argv + ["--expected-nonce", "7"]), contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as exc:
                v.main()
        self.assertEqual(exc.exception.code, 2)
