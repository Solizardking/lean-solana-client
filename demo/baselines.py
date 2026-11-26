#!/usr/bin/env python3
"""Reference baselines for the live demo (openssl via hashlib / pyca-cryptography, libsodium via
PyNaCl). Reference only: nothing here is linked into lsc output. Same `CR` line format as
demo/prog/live_crypto.lean:  CR <batch> <units> <ns> <ok> <hex|->
usage: baselines.py <kind> <len> <reps> <n_batches> <cpu>
kinds: sha256-openssl sha512-openssl ed-verify-openssl ed-verify-sodium ed-sign-openssl ed-sign-sodium
Python call overhead (~0.1-1 us/call) slightly understates the C libraries on the ed25519 rows."""
import os, sys, time, hashlib
from edrecord import SEED, MSG

kind, ln, reps, nb, cpu = sys.argv[1], *map(int, sys.argv[2:6])
try:
    os.sched_setaffinity(0, {cpu})
except OSError:
    pass
out = sys.stdout
now = time.perf_counter_ns

def emit(k, units, ns, ok, hx):
    out.write(f"CR {k} {units} {ns} {ok} {hx}\n"); out.flush()

if kind.startswith("sha"):
    data = b"\x5a" * ln
    h = hashlib.sha256 if kind == "sha256-openssl" else hashlib.sha512
    for k in range(nb):
        t0 = now()
        for _ in range(reps):
            d = h(data).digest()
        emit(k, ln * reps, now() - t0, 1, d.hex())
    sys.exit(0)

if kind.endswith("sodium"):
    import nacl.signing, nacl.bindings as nb_
    sk = nacl.signing.SigningKey(SEED); pk = sk.verify_key.encode()
    sig = sk.sign(MSG).signature
    fullsk = SEED + pk
    sign = lambda: nb_.crypto_sign(MSG, fullsk)[:64]
    def verify():
        try:
            nb_.crypto_sign_open(sig + MSG, pk); return 1
        except Exception:
            return 0
else:
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from cryptography.hazmat.primitives import serialization
    sk = Ed25519PrivateKey.from_private_bytes(SEED); vk = sk.public_key()
    sig = sk.sign(MSG)
    sign = lambda: sk.sign(MSG)
    def verify():
        try:
            vk.verify(sig, MSG); return 1
        except Exception:
            return 0

for k in range(nb):
    if "verify" in kind:
        t0 = now(); okc = 0
        for _ in range(reps):
            okc += verify()
        emit(k, reps, now() - t0, okc, "-")
    else:
        t0 = now()
        for _ in range(reps):
            s = sign()
        emit(k, reps, now() - t0, 1, s.hex())
