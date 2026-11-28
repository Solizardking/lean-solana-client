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
    args = [binary, "dur=3", "ip=127.0.0.1", f"advert=127.0.0.1:{endpoint[1]}"]
    process = subprocess.Popen(args, stdout=subprocess.PIPE, text=True)
    try:
        pull, sender = entry.recvfrom(2048)
        assert sender == endpoint and pull[:4] == bytes(4)
        data = bytearray(pull[344:])
        client_key = Ed25519PublicKey.from_public_bytes(bytes(data[4:36]))
        client_key.verify(pull[280:344], bytes(data))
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
