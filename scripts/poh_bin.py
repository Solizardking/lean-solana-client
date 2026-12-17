#!/usr/bin/env python3
"""Pack the Agave-produced slot fixture (tests/poh/fixtures, written by
scripts/shred_fixtures/src/bin/poh_fixtures.rs against Agave v4.4.2) into the
stdin stream that tests/poh/poh.lean reads.

Like scripts/shred_agave_bin.py this only transcribes: shred payloads come
from the .bin files, kind/index/FEC set from Agave's MANIFEST.txt, and the
expected values from Agave's SUMMARY.txt and entries.bin. Nothing is parsed
or hashed here, so every check on the Lean side is against Agave.

Stream (little-endian u64s):
  [leader pk 32][start hash 32][last hash 32][chained root seed 32]
  [entries][transactions][signatures][hashes][ticks]
  [entries_bytes][Agave's wincode Vec<Entry>, padded to 8]
  [shred count] then per shred, in MANIFEST order:
  [kind: 1 data, 2 code][index][fec_set_index][payload len][payload, padded to 8]
"""
import os
import struct
import sys


def pad8(b):
    return b + bytes(-len(b) % 8)


def main():
    d = sys.argv[1] if len(sys.argv) > 1 else "tests/poh/fixtures"
    rd = lambda n: open(os.path.join(d, n), "rb").read()
    leader = rd("leader.bin")
    assert len(leader) == 32
    summ = dict(l.strip().split("=", 1) for l in open(os.path.join(d, "SUMMARY.txt")) if l.strip())
    out = bytearray(leader)
    for k in ("start_hash", "last_hash", "chained_root_seed"):
        h = bytes.fromhex(summ[k])
        assert len(h) == 32, k
        out += h
    for k in ("entries", "transactions", "signatures", "hashes", "ticks"):
        out += struct.pack("<Q", int(summ[k]))
    ent = rd("entries.bin")
    assert len(ent) == int(summ["entries_bytes"])
    out += struct.pack("<Q", len(ent)) + pad8(ent)
    recs = []
    for line in open(os.path.join(d, "MANIFEST.txt")):
        if not line.strip():
            continue
        name, *fields = line.split()
        m = dict(x.split("=", 1) for x in fields)
        payload = rd(name)
        assert len(payload) == int(m["len"]), name
        assert m["kind"] in ("data", "code"), name
        recs.append((1 if m["kind"] == "data" else 2, int(m["index"]), int(m["fec_set_index"]), payload))
    out += struct.pack("<Q", len(recs))
    for kind, index, fec, payload in recs:
        out += struct.pack("<QQQQ", kind, index, fec, len(payload)) + pad8(payload)
    sys.stdout.buffer.write(bytes(out))


if __name__ == "__main__":
    main()
