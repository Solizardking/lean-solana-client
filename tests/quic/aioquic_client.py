#!/usr/bin/env python3
"""Reference client (aioquic) for benchmarks: same server, same ALPN, same workload as lsc-quic.
usage: aioquic_client.py HOST PORT ALPN MODE NBYTES [--client-cert]
prints handshake_us (connect → HandshakeCompleted) and total_us (start → reply/echo complete)."""
import asyncio, sys, time, ssl, struct, datetime, os
from aioquic.asyncio import connect
from aioquic.quic.configuration import QuicConfiguration
from aioquic.asyncio.protocol import QuicConnectionProtocol
from aioquic.quic.events import StreamDataReceived, HandshakeCompleted
host, port, alpn, mode, n = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
class P(QuicConnectionProtocol):
    def __init__(s, *a, **k):
        super().__init__(*a, **k); s.got = 0; s.done = asyncio.get_event_loop().create_future(); s.ths = None
    def quic_event_received(s, ev):
        if isinstance(ev, HandshakeCompleted): s.ths = time.perf_counter()
        if isinstance(ev, StreamDataReceived):
            s.got += len(ev.data)
            if ev.end_stream and not s.done.done(): s.done.set_result(True)
async def main():
    cfg = QuicConfiguration(is_client=True, alpn_protocols=[alpn], verify_mode=ssl.CERT_NONE, max_data=64 << 20, max_stream_data=64 << 20)
    if '--client-cert' in sys.argv:
        from cryptography import x509; from cryptography.x509.oid import NameOID
        from cryptography.hazmat.primitives.asymmetric import ed25519
        k = ed25519.Ed25519PrivateKey.generate(); nm = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, 'Solana node')])
        now = datetime.datetime.now(datetime.timezone.utc)
        cfg.certificate = x509.CertificateBuilder().subject_name(nm).issuer_name(nm).public_key(k.public_key()).serial_number(1).not_valid_before(now - datetime.timedelta(days=1)).not_valid_after(now + datetime.timedelta(days=9)).sign(k, None)
        cfg.private_key = k
    data = bytes((i * 7 + 3) & 255 for i in range(n))
    if alpn == 'perf': data = bytes(8) + data   # quinn-perf request header: download 0 bytes
    t0 = time.perf_counter()
    async with connect(host, port, configuration=cfg, create_protocol=P) as c:
        await c.wait_connected()
        if mode != 9:
            sid = c._quic.get_next_available_stream_id()
            c._quic.send_stream_data(sid, data, True); c.transmit()
            await asyncio.wait_for(c.done, 60)
        t1 = time.perf_counter()
        print(f'handshake_us={int((c.ths - t0) * 1e6)}\ntotal_us={int((t1 - t0) * 1e6)}\nstream_rx_bytes={c.got}')
asyncio.run(main())
