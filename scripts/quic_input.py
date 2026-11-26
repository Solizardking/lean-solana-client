#!/usr/bin/env python3
"""Build the stdin record for prog/quic/main_client.lean.
usage: quic_input.py HOST PORT ALPN MODE NBYTES [SEED_HEX] [DATAFILE]"""
import sys, struct, socket, os
host, port, alpn, mode, n = sys.argv[1], int(sys.argv[2]), sys.argv[3].encode(), int(sys.argv[4]), int(sys.argv[5])
seed = bytes.fromhex(sys.argv[6]) if len(sys.argv) > 6 and sys.argv[6] != '-' else os.urandom(32)
data = open(sys.argv[7], 'rb').read() if len(sys.argv) > 7 else bytes((i * 7 + 3) & 255 for i in range(n))
n = len(data)
rec = socket.inet_aton(host) + struct.pack('<HH', port, 0) + struct.pack('<QQ', mode, n) + seed
rec += (bytes([len(alpn)]) + alpn).ljust(256, b'\0') + data
assert len(rec) == 312 + n
sys.stdout.buffer.write(rec)
