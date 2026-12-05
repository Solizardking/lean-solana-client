"""Exercise public-endpoint mode on loopback; run after tests/run_gossip.sh.
Requires Python cryptography and unrestricted local UDP.
"""
import hashlib
import re
import socket
import struct
import subprocess
from contextlib import closing

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey

binary = "./out/gossip"
for invalid in ("1.2.3:8001", "256.0.0.1:9", "127.0.0.1:0", "127.0.0.1:65536", "127.0.0.1:9x"):
    result = subprocess.run([binary, "advert=" + invalid], capture_output=True, timeout=3)
    assert result.returncode != 0 and b"Invalid advert" in result.stdout, invalid

def udp():
    return socket.socket(socket.AF_INET, socket.SOCK_DGRAM)

with closing(udp()) as entry, closing(udp()) as peer:
    entry.bind(("127.0.0.1", 8001))
    peer.bind(("127.0.0.1", 0))
    entry.settimeout(5)
    peer.settimeout(3)
    with closing(udp()) as reserved:
        reserved.bind(("127.0.0.1", 0))
        endpoint = reserved.getsockname()
    args = [binary, "dur=3", "ip=127.0.0.1", f"advert=127.0.0.1:{endpoint[1]}", "shred=4242"]
    process = subprocess.Popen(args, stdout=subprocess.PIPE, text=True)
    try:
        pull, sender = entry.recvfrom(2048)
        assert sender == endpoint and pull[:4] == bytes(4)
        # Parse the CrdsFilter the way Agave/Firedancer do: Bloom { keys:
        # Vec<u64>, bits: BitVec<u64> = Option<Box<[u64]>> + u64 bit length,
        # num_bits_set }, mask u64, mask_bits u32 (floor 6 on Agave >= 4.x).
        off = 4
        (nkeys,) = struct.unpack_from("<Q", pull, off); off += 8 + 8 * nkeys
        assert pull[off] == 1, "BitVec Option tag"; off += 1
        (nwords,) = struct.unpack_from("<Q", pull, off); off += 8 + 8 * nwords
        (nbits,) = struct.unpack_from("<Q", pull, off); off += 8
        assert 0 < nbits <= 64 * nwords, (nbits, nwords)
        off += 8  # num_bits_set
        mask, mask_bits = struct.unpack_from("<QI", pull, off); off += 12
        assert mask_bits >= 6 and mask & ((1 << (64 - mask_bits)) - 1) == (1 << (64 - mask_bits)) - 1, (mask, mask_bits)
        signature = pull[off:off + 64]
        data = bytearray(pull[off + 64:])
        client_key = Ed25519PublicKey.from_public_bytes(bytes(data[4:36]))
        client_key.verify(signature, bytes(data))
        # ContactInfo: tag, pubkey, varint wallclock, u64 outset, u16 shred_version
        q = 36
        while data[q] & 0x80:
            q += 1
        q += 1 + 8
        assert struct.unpack_from("<H", data, q)[0] == 4242, "shred_version"
        port = endpoint[1]
        encoded_port = bytearray()
        while port >= 128:
            encoded_port.append(128 | (port & 127))
            port >>= 7
        encoded_port.append(port)
        assert data.endswith(socket.inet_aton(endpoint[0]) + bytes([1, 0, 0]) + encoded_port + bytes(1))
        key = Ed25519PrivateKey.generate()
        pub = key.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
        token = bytes(range(32))
        peer.sendto(struct.pack("<I", 4) + pub + token + key.sign(token), endpoint)
        pong, sender = peer.recvfrom(2048)
        digest = hashlib.sha256(b"SOLANA_PING_PONG" + token).digest()
        assert sender == endpoint and pong[:68] == struct.pack("<I", 5) + data[4:36] + digest
        client_key.verify(pong[68:], digest)
        data[4:36] = pub
        record = bytes(data)
        peer.sendto(struct.pack("<I", 1) + pub + struct.pack("<Q", 1) + key.sign(record) + record, endpoint)
        output, _ = process.communicate(timeout=6)
        assert process.returncode == 0 and re.search(r"SUMMARY nodes=1 records=1 verified=1 bad=0 malformed=0 pkts=2 pongs=1", output), output
        print("PASS advertised endpoint, signed gate Ping/Pong and verified PullResponse")
    finally:
        if process.poll() is None:
            process.kill()
        process.wait()
