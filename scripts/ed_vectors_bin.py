"""Pack tests/crypto/vectors/rfc8032_7_1.txt into the binary stdin format of ed_vectors.lean."""
import struct, sys, os
src = os.path.join(os.path.dirname(__file__), "..", "tests", "crypto", "vectors", "rfc8032_7_1.txt")
out = b""
for line in open(src):
    if line.startswith("#") or not line.strip(): continue
    name, sk, pk, msg, sig = line.split()
    m = b"" if msg == "-" else bytes.fromhex(msg)
    out += struct.pack("<Q", len(m)) + bytes.fromhex(sk) + bytes.fromhex(pk) + bytes.fromhex(sig) + m
sys.stdout.buffer.write(out)
