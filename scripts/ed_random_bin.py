"""Random Ed25519 cross-check records (seeded, reproducible) signed by libsodium (PyNaCl) as a
reference oracle only. Mode `malleable`: S replaced by S + L (must be rejected)."""
import struct, sys, random, nacl.signing
L = 2**252 + 27742317777372353535851937790883648493
mode = sys.argv[1] if len(sys.argv) > 1 else "random"
rng = random.Random(25519)
out = b""
for i in range(200 if mode == "random" else 20):
    seed = bytes(rng.getrandbits(8) for _ in range(32))
    msg = bytes(rng.getrandbits(8) for _ in range(rng.choice([0, 1, 31, 32, 63, 64, 100, 127, 128, 200, 511])))
    k = nacl.signing.SigningKey(seed)
    sig = k.sign(msg).signature
    if mode == "malleable":
        s = int.from_bytes(sig[32:], "little") + L
        sig = sig[:32] + s.to_bytes(32, "little")
    out += struct.pack("<Q", len(msg)) + seed + k.verify_key.encode() + sig + msg
sys.stdout.buffer.write(out)
