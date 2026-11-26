#!/usr/bin/env python3
"""Reference QUIC server (aioquic, used as an interop oracle only). ed25519 self-signed cert,
ALPN 'lsc-echo' (echo each bidi stream back) and 'lsc-bulk' (count bytes; on FIN reply the
8-byte little-endian count + FIN). Optional --require-client-cert to exercise CertificateRequest."""
import argparse, asyncio, datetime, ssl, struct, os
from aioquic.asyncio import serve
from aioquic.asyncio.protocol import QuicConnectionProtocol
from aioquic.quic.configuration import QuicConfiguration
from aioquic.quic.events import StreamDataReceived, HandshakeCompleted
from cryptography import x509
from cryptography.x509.oid import NameOID
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ed25519

def make_cert(d):
    key = ed25519.Ed25519PrivateKey.generate()
    name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, 'localhost')])
    now = datetime.datetime.now(datetime.timezone.utc)
    cert = (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(key.public_key())
            .serial_number(x509.random_serial_number()).not_valid_before(now - datetime.timedelta(days=1))
            .not_valid_after(now + datetime.timedelta(days=30))
            .add_extension(x509.SubjectAlternativeName([x509.DNSName('localhost')]), False).sign(key, None))
    c, k = os.path.join(d, 'cert.pem'), os.path.join(d, 'key.pem')
    open(c, 'wb').write(cert.public_bytes(serialization.Encoding.PEM))
    open(k, 'wb').write(key.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()))
    pk = key.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    open(os.path.join(d, 'pubkey.hex'), 'w').write(pk.hex())
    return c, k

class Proto(QuicConnectionProtocol):
    def __init__(self, *a, **k):
        super().__init__(*a, **k); self.count = {}
    def quic_event_received(self, ev):
        if isinstance(ev, StreamDataReceived):
            alpn = self._quic.tls.alpn_negotiated
            if alpn == 'lsc-echo':
                self._quic.send_stream_data(ev.stream_id, ev.data, ev.end_stream)
            else:
                self.count[ev.stream_id] = self.count.get(ev.stream_id, 0) + len(ev.data)
                if ev.end_stream:
                    self._quic.send_stream_data(ev.stream_id, struct.pack('<Q', self.count[ev.stream_id]), True)
            self.transmit()

async def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--port', type=int, default=4433); ap.add_argument('--dir', default='/tmp/lsc_quic')
    ap.add_argument('--require-client-cert', action='store_true'); a = ap.parse_args()
    os.makedirs(a.dir, exist_ok=True); c, k = make_cert(a.dir)
    cfg = QuicConfiguration(is_client=False, alpn_protocols=['lsc-echo', 'lsc-bulk'], max_data=64 << 20, max_stream_data=64 << 20)
    cfg.load_cert_chain(c, k)
    if a.require_client_cert: cfg.verify_mode = ssl.CERT_OPTIONAL
    await serve('127.0.0.1', a.port, configuration=cfg, create_protocol=Proto)
    print('ready', flush=True); await asyncio.Future()
asyncio.run(main())
