#!/usr/bin/env python3
"""AES-128-GCM test records for tests/crypto/gcm_vectors.lean + expected output.
mode 'nist': McGrew-Viega GCM spec test cases 1-4 (AES-128, 96-bit IV) + FIPS-197 C.1 block.
mode 'random': seeded random lengths, oracle = pyca/cryptography (reference only, not linked).
Writes the binary to stdout, expected lines to the path in argv[2]."""
import sys, struct, random
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
H = bytes.fromhex
def ecb(k, b):
    e = Cipher(algorithms.AES(k), modes.ECB()).encryptor(); return e.update(b) + e.finalize()
cases = []
if sys.argv[1] == 'nist':
    K = H('feffe9928665731c6d6a8f9467308308'); IV = H('cafebabefacedbaddecaf888')
    P = H('d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255')
    A = H('feedfacedeadbeeffeedfacedeadbeefabaddad2')
    cases = [(bytes(16), bytes(12), b'', b''), (bytes(16), bytes(12), b'', bytes(16)), (K, IV, b'', P), (K, IV, A, P[:60]),
             (H('000102030405060708090a0b0c0d0e0f'), bytes(12), b'', H('00112233445566778899aabbccddeeff'))]
    known = {0: '58e2fccefa7e3061367f1d57a4e7455a', 1: '0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf',
             2: '42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f59854d5c2af327cd64a62cf35abd2ba6fab4',
             3: '42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a47'}
else:
    r = random.Random(7)
    for n in list(range(0, 70)) + [255, 256, 1200, 1500, 4000]:
        cases.append((r.randbytes(16), r.randbytes(12), r.randbytes(r.choice([0, 1, 13, 16, 20, 33])), r.randbytes(n)))
    known = {}
out = sys.stdout.buffer; exp = []
for i, (k, iv, a, p) in enumerate(cases):
    out.write(k + iv + struct.pack('<QQ', len(a), len(p)) + a + p)
    s = AESGCM(k).encrypt(iv, p, a)
    if i in known: assert s.hex() == known[i], i
    blk = (p + bytes(16))[:16]
    exp += ['ecb=' + ecb(k, blk).hex() if len(p) >= 16 else None, 'seal=' + s.hex(), 'open=ok tamper=rejected']
with open(sys.argv[2], 'w') as f:
    for e in exp: f.write((e if e is not None else 'ecb=*') + '\n')
