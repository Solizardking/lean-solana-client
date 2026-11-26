#!/usr/bin/env python3
"""Local-only harness: fund a fresh payer on a LOCAL solana-test-validator, fetch a blockhash,
let out/lsc-tpu build+sign the transfer and send it over QUIC to the TPU, then confirm via RPC.
Refuses any non-loopback RPC/TPU address. usage: tpu_send.py [RPC_URL] [TPU host:port] [lamports]"""
import sys, json, os, time, struct, socket, subprocess, urllib.request
import nacl.signing
rpc = sys.argv[1] if len(sys.argv) > 1 else 'http://127.0.0.1:18899'
tpu = sys.argv[2] if len(sys.argv) > 2 else None
lam = int(sys.argv[3]) if len(sys.argv) > 3 else 1234567
assert rpc.startswith('http://127.0.0.1:') or rpc.startswith('http://localhost:'), 'local validator only'
A = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
def b58(b):
    n = int.from_bytes(b, 'big'); s = ''
    while n: n, r = divmod(n, 58); s = A[r] + s
    return '1' * (len(b) - len(b.lstrip(b'\0'))) + s
def b58d(s):
    n = 0
    for ch in s: n = n * 58 + A.index(ch)
    b = n.to_bytes((n.bit_length() + 7) // 8, 'big'); return b'\0' * (len(s) - len(s.lstrip('1'))) + b
def call(m, p=[]):
    r = urllib.request.urlopen(urllib.request.Request(rpc, json.dumps({'jsonrpc': '2.0', 'id': 1, 'method': m, 'params': p}).encode(), {'content-type': 'application/json'}))
    return json.loads(r.read())
if tpu is None:
    tpu = [n for n in call('getClusterNodes')['result']][0]['tpuQuic']
host, port = tpu.split(':'); assert host in ('127.0.0.1', 'localhost'), 'local TPU only'
seed = os.urandom(32); payer = bytes(nacl.signing.SigningKey(seed).verify_key)
to = bytes(nacl.signing.SigningKey(os.urandom(32)).verify_key)
sig = call('requestAirdrop', [b58(payer), 2_000_000_000])['result']
for _ in range(60):
    st = call('getSignatureStatuses', [[sig]])['result']['value'][0]
    if st and st.get('confirmationStatus') in ('confirmed', 'finalized'): break
    time.sleep(0.5)
bh = b58d(call('getLatestBlockhash', [{'commitment': 'confirmed'}])['result']['value']['blockhash'])
ident = os.urandom(32)
rec = socket.inet_aton(host) + struct.pack('<HH', int(port), 0) + struct.pack('<QQ', 1, 0) + ident
rec += (bytes([10]) + b'solana-tpu').ljust(256, b'\0') + seed + to + bh + struct.pack('<Q', lam)
t0 = time.time()
out = subprocess.run(['./out/lsc-tpu'], input=rec, capture_output=True, timeout=60).stdout.decode()
print(out, end='')
kv = dict(l.split('=', 1) for l in out.splitlines() if '=' in l)
txsig = b58(bytes.fromhex(kv['tx_signature']))
print('tx_signature_b58=' + txsig); print('payer=' + b58(payer)); print('recipient=' + b58(to))
landed = None
for _ in range(60):
    st = call('getSignatureStatuses', [[txsig], {'searchTransactionHistory': True}])['result']['value'][0]
    if st and st.get('confirmationStatus') in ('confirmed', 'finalized'): landed = st; break
    time.sleep(0.25)
print('landed=' + ('yes slot=%d err=%s status=%s' % (landed['slot'], landed['err'], landed['confirmationStatus']) if landed else 'no'))
print('landed_after_s=%.2f' % (time.time() - t0))
print('recipient_balance=%d' % call('getBalance', [b58(to), {'commitment': 'confirmed'}])['result']['value'])
