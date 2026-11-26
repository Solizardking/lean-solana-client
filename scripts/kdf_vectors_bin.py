#!/usr/bin/env python3
"""Records for tests/crypto/kdf_vectors.lean; expected lines → argv[1].
RFC 4231 HMAC-SHA256 cases 1-7, RFC 5869 A.1-A.3, RFC 7748 §5.2 (incl. 1 and 1000 iterations)
and §6.1 DH, plus seeded random cases against hmac/hashlib and pyca/cryptography (oracles only)."""
import sys, struct, hmac, hashlib, random
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
from cryptography.hazmat.primitives import hashes, serialization
H = bytes.fromhex; Q = lambda *a: struct.pack('<' + 'Q' * len(a), *a)
out = sys.stdout.buffer; exp = []
def mac(k, m, want=None):
    r = hmac.new(k, m, hashlib.sha256).hexdigest()
    if want: assert r.startswith(want)
    out.write(Q(1, len(k), len(m)) + k + m); exp.append('hmac=' + r)
def hk(salt, ikm, info, L, prk=None, okm=None):
    p = hmac.new(salt, ikm, hashlib.sha256).digest()
    o = HKDF(hashes.SHA256(), L, salt, info).derive(ikm)
    if prk: assert p.hex() == prk and o.hex() == okm
    out.write(Q(2, len(salt), len(ikm), len(info), L) + salt + ikm + info); exp.extend(['prk=' + p.hex(), 'okm=' + o.hex()])
def xx(k, u, want=None):
    r = X25519PrivateKey.from_private_bytes(k).exchange(X25519PublicKey.from_public_bytes(u)).hex() if want is None else want
    out.write(Q(3) + k + u); exp.append('x25519=' + r)
# RFC 4231
mac(b'\x0b' * 20, b'Hi There', 'b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7')
mac(b'Jefe', b'what do ya want for nothing?', '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843')
mac(b'\xaa' * 20, b'\xdd' * 50, '773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe')
mac(bytes(range(1, 26)), b'\xcd' * 50, '82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b')
mac(b'\x0c' * 20, b'Test With Truncation', 'a3b6167473100ee06e0c796c2955552b')
mac(b'\xaa' * 131, b'Test Using Larger Than Block-Size Key - Hash Key First', '60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54')
mac(b'\xaa' * 131, b'This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.', '9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2')
# RFC 5869
hk(H('000102030405060708090a0b0c'), b'\x0b' * 22, H('f0f1f2f3f4f5f6f7f8f9'), 42,
   '077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5', '3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865')
hk(bytes(range(0x60, 0xb0)), bytes(range(0x00, 0x50)), bytes(range(0xb0, 0x100)), 82,
   '06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244', 'b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71cc30c58179ec3e87c14c01d5c1f3434f1d87')
hk(b'', b'\x0b' * 22, b'', 42, '19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04', '8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8')
# RFC 7748 §5.2
xx(H('a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4'), H('e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c'),
   'c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552')
xx(H('4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d'), H('e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493'),
   '95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957')
out.write(Q(4, 1)); exp.append('iter=422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079')
out.write(Q(4, 1000)); exp.append('iter=684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51')
# RFC 7748 §6.1
a = H('77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a'); b = H('5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb')
out.write(Q(5) + a); exp.append('pub=8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a')
out.write(Q(5) + b); exp.append('pub=de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f')
xx(a, H('de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f'), '4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742')
# random
r = random.Random(11)
for i in range(40): mac(r.randbytes(r.choice([0, 1, 32, 63, 64, 65, 100])), r.randbytes(r.randrange(0, 600)))
for i in range(20): hk(r.randbytes(r.choice([0, 32])), r.randbytes(r.randrange(1, 80)), r.randbytes(r.randrange(0, 60)), r.randrange(1, 255))
for i in range(50): xx(r.randbytes(32), r.randbytes(32))
open(sys.argv[1], 'w').write('\n'.join(exp) + '\n')
