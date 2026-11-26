#!/usr/bin/env python3
"""16,000 seeded fuzz inputs for tests/quic/fuzz_frames.lean: random bytes, well-formed frames of
every type with extreme varints, truncations and bit flips."""
import random, struct, sys
r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
def var(v):
    if v < 64: return bytes([v])
    if v < 16384: return struct.pack('>H', v | 0x4000)
    if v < 1 << 30: return struct.pack('>I', v | 0x80000000)
    return struct.pack('>Q', v | 0xC000000000000000)
def rv(): return r.choice([0, 1, 63, 64, 16383, 16384, (1 << 30) - 1, 1 << 30, (1 << 62) - 1, r.randrange(1 << 62), r.randrange(5000)])
def frame():
    t = r.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x30, 0x31, r.randrange(256)])
    b = bytes([t])
    if t in (2, 3): b += var(rv()) + var(rv()) + var(r.choice([0, 1, 5, 300, rv()])) + var(rv()) + b''.join(var(rv()) for _ in range(r.randrange(8)))
    elif t == 6 or t == 0x31 or t == 7: b += (var(rv()) if t == 6 else b'') + var(rv()) + r.randbytes(r.randrange(64))
    elif 8 <= t <= 15: b += var(rv()) + var(rv()) + var(rv()) + r.randbytes(r.randrange(64))
    elif t == 0x18: b += var(rv()) + var(rv()) + bytes([r.randrange(256)]) + r.randbytes(r.randrange(40))
    else: b += b''.join(var(rv()) for _ in range(r.randrange(4))) + r.randbytes(r.randrange(16))
    return b
out = sys.stdout.buffer
for i in range(16000):
    k = i % 4
    if k == 0: d = r.randbytes(r.randrange(1, 1400))
    else: d = b''.join(frame() for _ in range(r.randrange(1, 6)))
    if k == 2 and d: d = d[:r.randrange(len(d))] or d
    if k == 3 and d:
        d = bytearray(d)
        for _ in range(r.randrange(1, 4)): d[r.randrange(len(d))] ^= 1 << r.randrange(8)
        d = bytes(d)
    d = d[:4000]
    out.write(struct.pack('<H', len(d)) + d)
