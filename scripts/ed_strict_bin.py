#!/usr/bin/env python3
"""Records for tests/crypto/ed_strict.lean + expected (argv[1]). Small-order A/R forgeries that
cofactorless RFC 8032 verify accepts must be rejected by verifyStrict; honest signatures pass both."""
import sys, struct, os, random
import nacl.signing
H = bytes.fromhex
small = [H('0100000000000000000000000000000000000000000000000000000000000000'),
         H('ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f'),
         H('0000000000000000000000000000000000000000000000000000000000000000'),
         H('0000000000000000000000000000000000000000000000000000000000000080'),
         H('c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a'),
         H('c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa'),
         H('26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05'),
         H('26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85')]
out = sys.stdout.buffer; exp = []
def rec(pk, sig, msg, plain, strict):
    out.write(pk + sig + struct.pack('<Q', len(msg)) + msg); exp.append(f'plain={plain} strict={strict}')
# forgery: A = identity, R = identity, S = 0 → [0]B - [k]O = O = R; plain (cofactorless) accepts, any message
rec(small[0], small[0] + bytes(32), b'forged by nobody', 1, 0)
rec(small[0], small[0] + bytes(32), b'', 1, 0)
# honest signatures
r = random.Random(5)
for i in range(20):
    k = nacl.signing.SigningKey(r.randbytes(32)); m = r.randbytes(r.randrange(0, 200))
    rec(bytes(k.verify_key), k.sign(m).signature, m, 1, 1)
# honest key, small-order R: plain rejects (wrong equation) and strict rejects
k = nacl.signing.SigningKey(bytes(32))
for R in small[4:]:
    rec(bytes(k.verify_key), R + bytes(32), b'x', 0, 0)
open(sys.argv[1], 'w').write('\n'.join(exp) + '\n')
