"""End-to-end checks for the batch verifier (scripts/lean_shred_verify.py).

Run 'bash scripts/build_shred_receipt.sh', then 'python3 tests/shred/batch_test.py'.
Anchored on the 64 shreds Agave v4.4.2 generated (tests/shred/fixtures); the
equivocation case builds two FEC sets with the repo's pure-Python generator.
"""
import contextlib
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
FIX = ROOT / "tests" / "shred" / "fixtures"
CLI = ROOT / "scripts" / "lean_shred_verify.py"
sys.path.insert(0, str(ROOT / "scripts"))
import lean_shred_verify as V  # noqa: E402

KEY = (FIX / "leader.bin").read_bytes()
B58 = V.b58encode(KEY)
FILES = sorted(FIX.glob("data_*.bin")) + sorted(FIX.glob("code_*.bin"))
AGAVE_ROOT = {l.split("merkle_root=")[1] for l in (FIX / "MANIFEST.txt").read_text().splitlines()}.pop()
OTHER = V.b58encode(hashlib.sha256(b"not the leader").digest())  # any 32 bytes


def gen_module():
    spec = importlib.util.spec_from_file_location("gen", ROOT / "scripts" / "gen_shred_expected.py")
    mod = importlib.util.module_from_spec(spec)
    with contextlib.redirect_stdout(io.StringIO()):
        spec.loader.exec_module(mod)
    return mod


def build_set(g, salt, slot=1000, fec=64, version=50093):
    """A signed 3 data + 2 coding Merkle FEC set (not resigned), like gen_shred_expected.py, with a salted body."""
    nd, nc = 3, 2
    ps = g.proof_size(nd + nc)
    common = lambda var, idx: struct.pack("<BQIHI", var, slot, idx, version, fec)  # noqa: E731
    out = []
    for i in range(nd):
        body = bytes((salt + 7 * i + j) & 0xFF for j in range(100 + 37 * i))
        flags = 0xC0 if i == nd - 1 else 0
        p = bytearray(64) + common(0x90 | ps, fec + i) + struct.pack("<HBH", 1, flags, 88 + len(body)) + body
        out.append(p + bytes(1203 - len(p)))
    for c in range(nc):
        p = bytearray(64) + common(0x60 | ps, fec + c) + struct.pack("<HHH", nd, nc, c)
        out.append(p + bytes((salt + 0xC0 + 3 * c + j) & 0xFF for j in range(1228 - len(p))))
    leaves = [hashlib.sha256(g.LEAF_PREFIX + bytes(p[64:len(p) - 20 * ps])).digest() for p in out]
    nodes = g.tree(leaves)
    sig = g.sign(g.SEED, nodes[-1])
    for k, p in enumerate(out):
        p[len(p) - 20 * ps:] = b"".join(g.proof(nodes, k, nd + nc))
        p[:64] = sig
    return [bytes(p) for p in out], nodes[-1].hex()


def pcap(frames, linktype=1):
    out = struct.pack("<IHHiIII", 0xA1B2C3D4, 2, 4, 0, 0, 65535, linktype)
    for f in frames:
        out += struct.pack("<IIII", 0, 0, len(f), len(f)) + f
    return out


def udp4(payload, dport, vlan=False):
    udp = struct.pack(">HHHH", 40000, dport, 8 + len(payload), 0) + payload
    ip = struct.pack(">BBHHHBBH4s4s", 0x45, 0, 20 + len(udp), 0, 0, 64, 17, 0, b"\x0a\0\0\1", b"\x0a\0\0\2") + udp
    eth = b"\x02" * 6 + b"\x04" * 6 + ((b"\x81\x00\x00\x01") if vlan else b"") + b"\x08\x00"
    return eth + ip


def udp6(payload, dport):
    udp = struct.pack(">HHHH", 40000, dport, 8 + len(payload), 0) + payload
    ip = struct.pack(">IHBB16s16s", 0x60000000, len(udp), 17, 64, b"\0" * 15 + b"\1", b"\0" * 15 + b"\2") + udp
    return b"\x02" * 6 + b"\x04" * 6 + b"\x86\xdd" + ip


class BatchVerifierTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def schedule(self, doc, name="schedule.json"):
        p = self.dir / name
        p.write_text(json.dumps(doc))
        return p

    def cli_schedule(self, leader=B58, slots=range(990, 1010)):
        return self.schedule({"epoch": 0, "leaderScheduleEntries": [{"slot": s, "leader": leader} for s in slots]})

    def write(self, name, data):
        p = self.dir / name
        p.write_bytes(data)
        return p

    def run_cli(self, *args, code=None):
        r = subprocess.run([sys.executable, str(CLI), *map(str, args)], capture_output=True, timeout=120, check=False)
        if code is not None:
            self.assertEqual(r.returncode, code, r.stderr.decode() + r.stdout.decode()[:2000])
        return json.loads(r.stdout) if r.stdout.strip() else None, r

    def test_agave_fixtures_verify_under_agaves_root(self):
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), "--glob", "*_*.bin", FIX, code=0)
        self.assertEqual(rec["schema"], "lsc.shred-batch-receipt.v1")
        self.assertEqual(rec["status"], "verified")
        self.assertEqual(rec["totals"]["verified"], 64)
        [slot] = rec["slots"]
        self.assertEqual((slot["slot"], slot["leader"]), ("1000", B58))
        [fec] = slot["fec_sets"]
        self.assertEqual(fec["merkle_root"], AGAVE_ROOT)
        self.assertEqual((fec["leader_signature"], fec["data_shreds_seen"], fec["coding_shreds_seen"]), ("verified", 32, 32))
        self.assertEqual(fec["completeness"], "all_data_shreds_present")
        self.assertTrue(slot["last_shred_in_slot_seen"] and slot["slot_complete_without_recovery"])
        nc = {c["check"]: c["detail"] for c in rec["not_checked"]}
        self.assertIn("64 verified shred(s) are resigned", nc["retransmitter_signature"])
        for k in ("leader_schedule_authenticity", "chained_merkle_root_linkage", "erasure_recovery_and_entry_reassembly",
                  "transaction_execution_and_consensus", "expected_shred_version"):
            self.assertIn(k, nc)

    def test_schedule_formats(self):
        hexkey = KEY.hex()
        docs = [
            ({"slots": {"1000": B58}}, []),
            ([{"slot": 1000, "leader": hexkey}], []),
            ({"jsonrpc": "2.0", "id": 1, "result": {B58: [0, 1, 4]}}, ["--epoch-first-slot", 996]),
            ([OTHER, B58], ["--first-slot", 999]),
        ]
        for i, (doc, extra) in enumerate(docs):
            rec, _ = self.run_cli("--leader-schedule", self.schedule(doc, f"s{i}.json"), *extra, FIX / "data_00.bin", code=0)
            self.assertEqual(rec["slots"][0]["fec_sets"][0]["merkle_root"], AGAVE_ROOT, doc)
        for doc, extra in [({B58: [4]}, []), ({"slots": {"1000": "not-a-key"}}, []), ([{"slot": 1000, "leader": B58}, {"slot": 1000, "leader": OTHER}], []), ({"x": 1}, [])]:
            self.run_cli("--leader-schedule", self.schedule(doc, "bad.json"), *extra, FIX / "data_00.bin", code=2)

    def test_wrong_leader_rejects_every_shred(self):
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(OTHER), *FILES, code=1)
        self.assertEqual(rec["status"], "rejected")
        self.assertEqual(rec["totals"]["by_reason"], {"invalid_leader_signature": 64})
        fec = rec["slots"][0]["fec_sets"][0]
        self.assertEqual((fec["leader_signature"], fec["merkle_root"], fec["shreds_bad_signature"]), ("failed", None, 64))

    def test_slot_missing_from_schedule_is_unverified_not_verified(self):
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(slots=[5]), *FILES[:4], code=1)
        self.assertEqual(rec["totals"]["unverified"], 4)
        self.assertEqual(rec["totals"]["by_reason"], {"slot_not_in_leader_schedule": 4})
        fec = rec["slots"][0]["fec_sets"][0]
        self.assertEqual((fec["leader_signature"], fec["shreds_without_trusted_leader"]), ("no_trusted_leader", 4))
        self.assertIsNone(rec["slots"][0]["leader"])

    def test_malformed_inputs_are_rejected_with_reasons_and_the_rest_still_verify(self):
        d = bytearray((FIX / "data_01.bin").read_bytes())
        files = [
            self.write("short.bin", bytes(40)),
            self.write("oversize.bin", bytes(1300)),
            self.write("variant.bin", bytes(d[:64]) + b"\x00" + bytes(d[65:])),
            self.write("length.bin", bytes(d[:1200])),
            self.write("body.bin", bytes(d[:500]) + bytes([d[500] ^ 1]) + bytes(d[501:])),
            FIX / "data_00.bin",
        ]
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), *files, code=1)
        self.assertEqual(rec["status"], "partial")
        self.assertEqual(rec["totals"]["verified"], 1)
        reasons = {Path(x["source"]).name: x["reason"] for x in rec["rejected"]}
        self.assertEqual(reasons, {"short.bin": "short_input", "oversize.bin": "oversize_input",
                                   "variant.bin": "unsupported_variant", "length.bin": "wrong_payload_length",
                                   "body.bin": "invalid_leader_signature"})
        self.assertEqual(rec["slots"][0]["fec_sets"][0]["leader_signature"], "mixed")

    def test_retransmitter_signature_is_reported_not_checked(self):
        d = bytearray((FIX / "data_00.bin").read_bytes())
        d[-1] ^= 0xFF  # last byte of the retransmitter signature on a resigned shred
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), self.write("resigned.bin", bytes(d)), code=0)
        self.assertEqual(rec["totals"]["verified"], 1)
        self.assertIn("1 verified shred(s) are resigned",
                      {c["check"]: c["detail"] for c in rec["not_checked"]}["retransmitter_signature"])

    def test_duplicates_and_repair_nonce(self):
        d = (FIX / "data_00.bin").read_bytes()
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), FIX / "data_00.bin", self.write("copy.bin", d),
                              self.write("repair.bin", (FIX / "code_00.bin").read_bytes() + b"\1\2\3\4"), code=0)
        t = rec["totals"]
        self.assertEqual((t["inputs"], t["duplicates"], t["verified"], t["repair_nonce_stripped"]), (3, 1, 2, 1))

    def test_expected_shred_version(self):
        self.run_cli("--leader-schedule", self.cli_schedule(), "--expected-shred-version", 50093, *FILES[:2], code=0)
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), "--expected-shred-version", 1, *FILES[:2], code=1)
        self.assertEqual(rec["totals"]["by_reason"], {"shred_version_mismatch": 2})
        self.assertNotIn("expected_shred_version", {c["check"] for c in rec["not_checked"]})

    def test_pcap_capture(self):
        payloads = [f.read_bytes() for f in FILES]
        frames = [udp4(p, 8002, vlan=(i % 5 == 0)) for i, p in enumerate(payloads[:40])]
        frames += [udp6(p, 8002) for p in payloads[40:]]
        frames += [udp4(payloads[0], 9999), udp4(b"gossip" * 50, 8002), b"\xff" * 6 + b"\x02" * 6 + b"\x08\x06" + bytes(28)]
        cap = self.write("turbine.pcap", pcap(frames))
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), "--port", 8002, cap, code=0)
        self.assertEqual(rec["totals"]["verified"], 64)
        self.assertEqual(rec["inputs"]["skipped_packets"], {"other_port": 1, "not_shred_sized": 1, "not_udp": 1})
        self.assertEqual(rec["inputs"]["captures"][0]["format"], "pcap")
        self.assertEqual(rec["inputs"]["captures"][0]["sha256"], hashlib.sha256(cap.read_bytes()).hexdigest())
        self.assertEqual(rec["slots"][0]["fec_sets"][0]["merkle_root"], AGAVE_ROOT)
        # Linux cooked capture (tcpdump -i any)
        sll = [b"\0\0\0\1\0\6" + b"\2" * 6 + b"\0\0" + b"\x08\x00" + udp4(p, 8002)[14:] for p in payloads[:3]]
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), self.write("any.pcap", pcap(sll, 113)), code=0)
        self.assertEqual(rec["totals"]["verified"], 3)
        self.run_cli("--leader-schedule", self.cli_schedule(), self.write("x.pcapng", b"\x0a\x0d\x0d\x0a" + bytes(40)), code=2)
        self.run_cli("--leader-schedule", self.cli_schedule(), self.write("cut.pcap", pcap(frames[:2])[:-10]), code=2)

    def test_conflicting_signed_roots_are_flagged(self):
        g = gen_module()
        a, root_a = build_set(g, 0)
        b, root_b = build_set(g, 1)
        self.assertNotEqual(root_a, root_b)
        files = [self.write(f"a{i}.bin", p) for i, p in enumerate(a)] + [self.write(f"b{i}.bin", p) for i, p in enumerate(b[:2])]
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), *files[:5], code=0)
        fec = rec["slots"][0]["fec_sets"][0]
        self.assertEqual((fec["merkle_root"], fec["fec_set_index"], fec["num_data_shreds"]), (root_a, 64, 3))
        self.assertIn("0 verified shred(s) are resigned",
                      {c["check"]: c["detail"] for c in rec["not_checked"]}["retransmitter_signature"])
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), *files, code=1)
        fec = rec["slots"][0]["fec_sets"][0]
        self.assertIsNone(fec["merkle_root"])
        self.assertEqual(fec["conflicting_merkle_roots"], sorted([root_a, root_b]))
        self.assertEqual(rec["totals"]["fec_sets_with_conflicting_roots"], 1)
        self.assertEqual(rec["status"], "partial")

    def test_partial_fec_set_completeness(self):
        g = gen_module()
        s, _ = build_set(g, 3)
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), self.write("d0.bin", s[0]), self.write("c0.bin", s[3]),
                              self.write("c1.bin", s[4]), code=0)
        fec = rec["slots"][0]["fec_sets"][0]
        self.assertEqual(fec["completeness"], "recoverable_but_recovery_not_implemented")
        self.assertFalse(rec["slots"][0]["slot_complete_without_recovery"])

    def test_per_shred_and_self_test(self):
        rec, _ = self.run_cli("--leader-schedule", self.cli_schedule(), "--per-shred", *FILES[:3], code=0)
        self.assertEqual([x["status"] for x in rec["shreds"]], ["verified"] * 3)
        r = subprocess.run([sys.executable, str(CLI), "--self-test"], capture_output=True, timeout=120, check=False)
        self.assertEqual(r.returncode, 0, r.stderr.decode())
        self.assertEqual(json.loads(r.stdout)["self_test"], "passed")

    def test_base58_round_trip(self):
        self.assertEqual(B58, "EMtq5F54UxgEwYx1bmZpRJXNodBPPqjFekwQZNjpzH3w")
        self.assertEqual(V.b58decode(B58), KEY)
        self.assertEqual(V.b58decode("11111111111111111111111111111111"), bytes(32))
        with self.assertRaises(ValueError):
            V.b58decode("0OIl" * 9)


if __name__ == "__main__":
    unittest.main()
