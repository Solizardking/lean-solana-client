#!/usr/bin/env bash
# QUIC/TLS interop (all local): lsc-quic vs aioquic (echo + upload), vs quinn-perf (upload,
# exercises 1-RTT key update) if QUINN_PERF is built, lsc-tpu vs a LOCAL solana-test-validator
# (tx must land) if one answers on 127.0.0.1:18899, and 3 x 16,000 parser fuzz cases.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
python3 scripts/gen_sha2.py >/dev/null; python3 scripts/gen_ed25519.py >/dev/null; python3 scripts/gen_cert.py >/dev/null
B="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean prog/crypto/x25519.lean prog/crypto/aesgcm.lean prog/crypto/hkdf.lean prog/net/sys.lean prog/quic/proto.lean prog/quic/cert_gen.lean prog/quic/client.lean"
$L build out/lsc-quic $B prog/quic/main_client.lean >/dev/null 2>&1 || { echo "FAIL build lsc-quic"; exit 1; }
$L build out/lsc-tpu $B prog/solana/tx.lean prog/solana/main_tpu.lean >/dev/null 2>&1 || { echo "FAIL build lsc-tpu"; exit 1; }
$L build out/fuzzq $B tests/quic/fuzz_frames.lean >/dev/null 2>&1 || { echo "FAIL build fuzz"; exit 1; }
for seed in 1 2 3; do
  python3 scripts/fuzz_frames_bin.py $seed > /tmp/lsc_fz.bin
  if timeout 60 ./out/fuzzq < /tmp/lsc_fz.bin | grep -q "fuzz_cases=16000 crashed=0"; then echo "PASS fuzz frames+datagrams seed $seed (16000/16000, no crash/hang)"; else echo "FAIL fuzz seed $seed"; fail=1; fi
done
AQP=${AQP:-14433}; D=$(mktemp -d)
python3 tests/quic/aioquic_server.py --port $AQP --dir $D > $D/srv.log 2>&1 & SP=$!
for i in $(seq 50); do grep -q ready $D/srv.log 2>/dev/null && break; sleep 0.1; done
for n in 0 1 1200 5000 100000; do
  python3 scripts/quic_input.py 127.0.0.1 $AQP lsc-echo 0 $n > $D/in.bin
  out=$(timeout 30 ./out/lsc-quic < $D/in.bin)
  if echo "$out" | grep -q "^result=0" && echo "$out" | grep -q "^echo_match=1" && echo "$out" | grep -q "^server_pubkey=$(cat $D/pubkey.hex)"; then echo "PASS aioquic echo $n B (handshake, CertificateVerify key = server cert key)"; else echo "FAIL aioquic echo $n"; fail=1; fi
done
python3 scripts/quic_input.py 127.0.0.1 $AQP lsc-bulk 2 10000000 > $D/in.bin
out=$(timeout 60 ./out/lsc-quic < $D/in.bin)
if echo "$out" | grep -q "^reply=8096980000000000"; then echo "PASS aioquic upload 10 MB (server counted 10,000,000 B)"; else echo "FAIL aioquic upload"; fail=1; fi
kill $SP 2>/dev/null
QP=${QUINN_PERF:-/workspace/ref/quinn/target/release/quinn-perf}
if [ -x "$QP" ]; then
  openssl pkey -in $D/key.pem -out $D/key8.pem 2>/dev/null
  $QP server --listen 127.0.0.1:14500 -k $D/key8.pem -c $D/cert.pem --stream-receive-window 64M --receive-window 64M > $D/qp.log 2>&1 & QPID=$!
  sleep 0.5
  python3 - $D <<'PY'
import struct, sys
open(sys.argv[1] + '/perf.bin', 'wb').write(struct.pack('>Q', 0) + bytes((i * 7 + 3) & 255 for i in range(20_000_000)))
PY
  python3 scripts/quic_input.py 127.0.0.1 14500 perf 2 0 - $D/perf.bin > $D/in.bin
  out=$(timeout 60 ./out/lsc-quic < $D/in.bin)
  if echo "$out" | grep -q "^result=0" && echo "$out" | grep -q "^acked_bytes=20000008"; then echo "PASS quinn-perf upload 20 MB ($(echo "$out" | grep key_updates))"; else echo "FAIL quinn-perf upload"; fail=1; fi
  kill $QPID 2>/dev/null
else echo "SKIP quinn-perf (not built)"; fi
if curl -s -m 2 127.0.0.1:18899 -X POST -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok; then
  out=$(timeout 120 python3 scripts/tpu_send.py)
  if echo "$out" | grep -q "^landed=yes" && echo "$out" | grep -q "^recipient_balance=1234567"; then echo "PASS solana-test-validator TPU: Lean-signed transfer landed ($(echo "$out" | grep ^landed=))"; else echo "FAIL TPU"; fail=1; fi
else echo "SKIP TPU (no local solana-test-validator on 127.0.0.1:18899)"; fi
rm -rf $D
exit $fail
