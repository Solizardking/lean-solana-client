"""The single ed25519 test record used by every live ed25519 row (fixed seed, fixed message).
`record()` packs it in the stdin layout read by demo/prog/live_crypto.lean; the signature in the
record comes from libsodium (PyNaCl) when available, else from pyca-cryptography (both are
deterministic RFC 8032, so identical)."""
import struct
SEED = bytes(range(32))
MSG = b"lean solana client live demo: a 128-byte message, signed once and verified over and over!!" .ljust(128, b".")

def keypair_sig():
    try:
        import nacl.signing
        k = nacl.signing.SigningKey(SEED)
        return k.verify_key.encode(), k.sign(MSG).signature
    except ImportError:
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
        from cryptography.hazmat.primitives import serialization as s
        k = Ed25519PrivateKey.from_private_bytes(SEED)
        pk = k.public_key().public_bytes(s.Encoding.Raw, s.PublicFormat.Raw)
        return pk, k.sign(MSG)

def record():
    pk, sig = keypair_sig()
    return struct.pack("<Q", len(MSG)) + SEED + pk + sig + MSG
