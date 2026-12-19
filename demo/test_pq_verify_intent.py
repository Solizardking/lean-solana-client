"""Offline integration tests: mocked RPC, real pinned Rust verifier."""
from argparse import Namespace
import base64
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import pq_verify_intent as v
from pq_registry import b58encode, derive_record_pda


class PqIntentTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        fixture = v.DEFAULT_HOST.parent / "examples/synthetic"
        c, k, s, p = subprocess.check_output(
            [fixture], input=v.address(v.GENESIS) + v.address(v.PROGRAM),
        ).decode().splitlines()
        cls.envelope = dict(nonce=7, expires_slot=15, key_hex=k, signature_hex=s, proof_hex=p)
        cls.authority = b58encode(bytes([4]) * 32)
        b = bytearray(120)
        b[:10] = b"CLWDPQKR\x01\x01"
        b[16:48] = bytes([4]) * 32
        b[48:80] = bytes.fromhex(c)
        b[80] = 32
        cls.record = bytes(b)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.args = Namespace(authority=self.authority, verifier=b58encode(bytes([3]) * 32),
                              action_digest="05" * 32, expected_nonce=7,
                              envelope=Path(tmp.name) / "intent.json", host=v.DEFAULT_HOST)
        self.genesis = v.GENESIS
        self.response = dict(context=dict(slot=12), value=dict(
            owner=v.PROGRAM, executable=False,
            data=[base64.b64encode(self.record).decode(), "base64"]))
        self.args.envelope.write_text(json.dumps(self.envelope))
        self.calls = []

    def rpc(self, method, params):
        self.calls.append(method)
        if method == "getGenesisHash":
            self.assertEqual(params, [])
            return self.genesis
        self.assertEqual(method, "getAccountInfo")
        self.assertEqual(params, [derive_record_pda(self.authority, v.PROGRAM)[0],
                                  dict(encoding="base64", commitment="finalized")])
        return self.response

    def test_accepts_and_never_consumes(self):
        result = v.verify(self.args, self.rpc)
        self.assertTrue(result["registry_record_checked"])
        self.assertTrue(result["signature_valid"])
        self.assertFalse(result["nonce_consumed"])
        self.assertFalse(result["action_executed"])
        self.assertEqual(self.calls, ["getGenesisHash", "getAccountInfo"])

    def test_rejects_wrong_cluster(self):
        self.genesis = "wrong"
        with self.assertRaisesRegex(ValueError, "genesis"):
            v.verify(self.args, self.rpc)
        self.assertEqual(self.calls, ["getGenesisHash"])

    def test_rejects_missing_record(self):
        self.response["value"] = None
        with self.assertRaisesRegex(ValueError, "no finalized"):
            v.verify(self.args, self.rpc)

    def test_rejects_wrong_owner(self):
        self.response["value"]["owner"] = self.authority
        with self.assertRaisesRegex(ValueError, "owner"):
            v.verify(self.args, self.rpc)

    def test_rejects_expired(self):
        self.response["context"]["slot"] = 16
        with self.assertRaisesRegex(ValueError, "Expired"):
            v.verify(self.args, self.rpc)

    def test_rejects_wrong_nonce(self):
        self.args.expected_nonce = 8
        with self.assertRaisesRegex(ValueError, "NonceMismatch"):
            v.verify(self.args, self.rpc)

    def test_rejects_changed_action(self):
        self.args.action_digest = "06" * 32
        with self.assertRaisesRegex(ValueError, "Signature"):
            v.verify(self.args, self.rpc)

    def test_rejects_rotated_commitment(self):
        data = bytearray(self.record)
        data[48] ^= 1
        self.response["value"]["data"][0] = base64.b64encode(data).decode()
        with self.assertRaisesRegex(ValueError, "UnregisteredKey"):
            v.verify(self.args, self.rpc)
