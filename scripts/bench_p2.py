#!/usr/bin/env python3
"""P2 benchmarks, all on loopback on this box. Prints a text report and writes
evidence/p2/bench.json. Servers: aioquic 1.9.2 (Python), quinn-perf (Rust, quinn master),
solana-test-validator 4.3.1 TPU (if running on 127.0.0.1:18899). Clients: lsc (this repo),
aioquic client, quinn-perf client. Same machine, same session, interleaved runs."""
import subprocess, os, sys, time, json, struct, statistics, tempfile, re
R = os.path.dirname(os.path.abspath(__file__)) + '/..'; os.chdir(R)
QP = os.environ.get('QUINN_PERF', '/workspace/ref/quinn/target/release/quinn-perf')
N = int(os.environ.get('N', '20'))
D = tempfile.mkdtemp(); res = {}
def kv(out): return dict(l.split('=', 1) for l in out.splitlines() if '=' in l)
def run(cmd, inp=None, t=120): return subprocess.run(cmd, input=inp, capture_output=True, timeout=t).stdout.decode()
def stat(xs): xs = sorted(xs); return {'n': len(xs), 'median': statistics.median(xs), 'min': xs[0], 'max': xs[-1]}
def rec(name, xs, unit):
    s = stat(xs); s['unit'] = unit; res[name] = s
    print(f"{name:52s} median {s['median']:>10.1f} {unit}  (min {s['min']:.1f}, max {s['max']:.1f}, n={s['n']})", flush=True)
def lsc_in(port, alpn, mode, n, path=None):
    a = ['python3', 'scripts/quic_input.py', '127.0.0.1', str(port), alpn, str(mode), str(n)] + (['-', path] if path else [])
    return subprocess.run(a, capture_output=True).stdout
# crypto
print('== crypto (pinned to one core) ==')
g, x, h = [], [], []
for i in range(5):
    k = kv(run(['taskset', '-c', '3', './out/bench_p2'])); g.append(int(k['aes128gcm_seal_1200B_MBps'])); x.append(int(k['x25519_ops_per_s'])); h.append(int(k['hkdf_expand_label_per_s']))
rec('lsc AES-128-GCM seal, 1200 B packets', g, 'MB/s'); rec('lsc X25519', x, 'ops/s'); rec('lsc HKDF-Expand-Label', h, 'ops/s')
og, ox = [], []
for i in range(3):
    o = run(['taskset', '-c', '3', 'openssl', 'speed', '-elapsed', '-seconds', '2', '-bytes', '1200', '-evp', 'aes-128-gcm'])
    og.append(float(re.findall(r'AES-128-GCM\s+([\d.]+)k', o)[-1]) * 1000 / 1e6)
    o = run(['taskset', '-c', '3', 'openssl', 'speed', '-elapsed', '-seconds', '2', 'ecdhx25519'])
    ox.append(float(o.strip().split()[-1]))
rec('openssl 3.5 AES-128-GCM (AES-NI+PCLMUL/AVX), 1200 B', og, 'MB/s'); rec('openssl 3.5 X25519', ox, 'ops/s')
# servers
aq = subprocess.Popen(['python3', 'tests/quic/aioquic_server.py', '--port', '24433', '--dir', D], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
aq.stdout.readline()
subprocess.run(['openssl', 'pkey', '-in', D + '/key.pem', '-out', D + '/key8.pem'], capture_output=True)
qp = subprocess.Popen(['taskset', '-c', '4,5', QP, 'server', '--listen', '127.0.0.1:24500', '-k', D + '/key8.pem', '-c', D + '/cert.pem', '--stream-receive-window', '64M', '--receive-window', '64M'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
time.sleep(0.5)
print('== handshake latency (client start → handshake complete at client; loopback) ==')
for srv, port, alpn in (('aioquic server', 24433, 'lsc-echo'), ('quinn server', 24500, 'perf')):
    L, A = [], []
    inp = lsc_in(port, alpn, 0 if alpn == 'lsc-echo' else 2, 8 if alpn == 'perf' else 1)
    if alpn == 'perf': inp = inp[:312] + bytes(8)
    for i in range(N):
        k = kv(run(['taskset', '-c', '2', './out/lsc-quic'], inp)); L.append(int(k['handshake_us']) / 1000)
        k = kv(run(['taskset', '-c', '2', 'python3', 'tests/quic/aioquic_client.py', '127.0.0.1', str(port), alpn, '0', '1']))
        A.append(int(k['handshake_us']) / 1000)
    rec(f'lsc client → {srv}', L, 'ms'); rec(f'aioquic client → {srv}', A, 'ms')
print('== upload throughput (one stream, loopback) ==')
for size in (50_000_000,):
    path = D + '/perf.bin'; open(path, 'wb').write(bytes(8) + bytes((i * 7 + 3) & 255 for i in range(size)))
    inp = lsc_in(24500, 'perf', 2, 0, path)
    L, Q, A = [], [], []
    for i in range(5):
        k = kv(run(['taskset', '-c', '2', './out/lsc-quic'], inp))
        assert k['result'] == '0' and k['acked_bytes'] == str(size + 8), k
        L.append((size + 8) / ((int(k['total_us']) - int(k['handshake_us'])) / 1e6) / 1e6)
        o = run(['taskset', '-c', '2', QP, 'client', '127.0.0.1:24500', '--upload-size', str(size), '--download-size', '0', '--duration', '3', '--interval', '3'], t=30)
        m = re.search(r'P50\s+│\s+([\d.]+)(ms|s)', o); dur = float(m.group(1)) / (1000 if m.group(2) == 'ms' else 1)
        Q.append(size / dur / 1e6)
        t0 = time.time(); k = kv(run(['taskset', '-c', '2', 'python3', 'tests/quic/aioquic_client.py', '127.0.0.1', '24500', 'perf', '2', str(size)], t=120))
        A.append(size / ((int(k['total_us']) - int(k['handshake_us'])) / 1e6) / 1e6)
    rec('lsc client → quinn server, 50 MB upload', L, 'MB/s'); rec('quinn-perf client → quinn server, 50 MiB (P50)', Q, 'MB/s'); rec('aioquic client → quinn server, 50 MB upload', A, 'MB/s')
    inp = lsc_in(24433, 'lsc-bulk', 2, 10_000_000); L, A = [], []
    for i in range(3):
        k = kv(run(['taskset', '-c', '2', './out/lsc-quic'], inp)); L.append(10e6 / ((int(k['total_us']) - int(k['handshake_us'])) / 1e6) / 1e6)
        k = kv(run(['taskset', '-c', '2', 'python3', 'tests/quic/aioquic_client.py', '127.0.0.1', '24433', 'lsc-bulk', '2', '10000000'], t=120)); A.append(10e6 / ((int(k['total_us']) - int(k['handshake_us'])) / 1e6) / 1e6)
    rec('lsc client → aioquic server, 10 MB upload', L, 'MB/s'); rec('aioquic client → aioquic server, 10 MB upload', A, 'MB/s')
aq.kill(); qp.kill()
try:
    run(['curl', '-s', '-m', '2', '127.0.0.1:18899', '-X', 'POST', '-H', 'content-type: application/json', '-d', '{"jsonrpc":"2.0","id":1,"method":"getHealth"}'])
    print('== Solana TPU (local solana-test-validator 4.3.1) ==')
    L, A, landed = [], [], 0
    for i in range(10):
        k = kv(run(['python3', 'scripts/tpu_send.py'], t=120)); L.append(int(k['handshake_us']) / 1000); landed += k['landed'].startswith('yes')
        k = kv(run(['python3', 'tests/quic/aioquic_client.py', '127.0.0.1', '18002', 'solana-tpu', '9', '0', '--client-cert'])); A.append(int(k['handshake_us']) / 1000)
    rec('lsc TPU client → agave TPU (handshake incl. client cert)', L, 'ms'); rec('aioquic client → agave TPU (handshake, client cert)', A, 'ms')
    res['tpu_landed'] = f'{landed}/10'; print(f'Lean-signed transfers landed: {landed}/10')
except Exception as e: print('TPU skipped', e)
json.dump(res, open('evidence/p2/bench.json', 'w'), indent=1)
