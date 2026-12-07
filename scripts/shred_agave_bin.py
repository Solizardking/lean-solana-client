#!/usr/bin/env python3
"""Pack the Agave-produced shred fixtures into the stdin stream that
tests/shred/agave.lean reads.

The fixtures in tests/shred/fixtures/ were written by scripts/shred_fixtures
(Agave v4.4.2's own Shredder; provenance in the README there). This script
only transcribes: payload bytes come from the .bin files, and each shred's
kind, index and Merkle root come from Agave's own reports in MANIFEST.txt.
It parses nothing and hashes nothing, so the Lean side's parse, proof walk and
signature check are compared against Agave, not against this script.

Stream (little-endian u64s):
  [leader pubkey 32][Agave's Merkle root 32][shred count u64]
  then per shred, in MANIFEST order:
  [kind u64: 1 data, 2 code][index u64][payload len u64][payload]
"""
import os
import struct
import sys


def main():
    d = sys.argv[1] if len(sys.argv) > 1 else "tests/shred/fixtures"
    with open(os.path.join(d, "leader.bin"), "rb") as f:
        leader = f.read()
    assert len(leader) == 32, "leader.bin must be a 32-byte pubkey"
    recs, roots = [], set()
    with open(os.path.join(d, "MANIFEST.txt")) as f:
        for line in f:
            if not line.strip():
                continue
            name, *fields = line.split()
            m = dict(x.split("=", 1) for x in fields)
            with open(os.path.join(d, name), "rb") as g:
                payload = g.read()
            assert len(payload) == int(m["len"]), (name, len(payload))
            assert m["kind"] in ("data", "code"), name
            roots.add(m["merkle_root"])
            recs.append((1 if m["kind"] == "data" else 2, int(m["index"]), payload))
    assert len(roots) == 1, "fixture should be one FEC set with one Merkle root"
    out = bytearray(leader)
    out += bytes.fromhex(roots.pop())
    out += struct.pack("<Q", len(recs))
    for kind, index, payload in recs:
        out += struct.pack("<QQQ", kind, index, len(payload))
        out += payload
    sys.stdout.buffer.write(bytes(out))


if __name__ == "__main__":
    main()
