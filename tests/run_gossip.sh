#!/usr/bin/env bash
# Gossip client: wire-format vectors (hand-computed bytes, RFC 8032, pong
# hash), the UDP syscall probe, and the two-socket loopback exchange.
# NOTE: the original dev sandbox's seccomp profile returned EPERM for
# unconnected sendto/sendmsg (the probe prints -1 there, 8 on an
# unrestricted host). Live-cluster reachability needs a host whose public
# IPv4 is 1:1 with the UDP socket -- see deploy/README.md.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
export PATH="$HOME/.elan/bin:$PATH"   # lsc shells out to `lean`
mkdir -p out
# never report on a stale binary from an earlier build
rm -f out/gossip_vectors out/udp_probe out/gossip
CRYPTO="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean"
GOSSIP="prog/gossip/strdata.lean prog/gossip/net.lean prog/gossip/wire.lean"

python3 scripts/gen_gossip_strdata.py > prog/gossip/strdata.lean || { echo "FAIL gen strdata"; exit 1; }
python3 scripts/gen_gossip_expected.py > tests/gossip/expected.lean || { echo "FAIL gen expected"; exit 1; }

$L build out/gossip_vectors $CRYPTO $GOSSIP tests/gossip/expected.lean tests/report.lean tests/gossip/vectors.lean >/dev/null 2>&1 \
  || { echo "FAIL build vectors"; fail=1; }
if [ -x out/gossip_vectors ]; then
  out=$(./out/gossip_vectors)
  echo "$out"
  n=$(echo "$out" | grep -c "^PASS ")
  [ "$n" = 6 ] && echo "PASS gossip vectors (6/6)" || { echo "FAIL gossip vectors ($n/6)"; fail=1; }
fi

$L build out/udp_probe prog/pp_lib.lean prog/gossip/net.lean tests/gossip/probe.lean >/dev/null 2>&1 \
  || { echo "FAIL build probe"; fail=1; }
if [ -x out/udp_probe ]; then
  # probe prints raw syscall results; sendto (unconnected) is expected to
  # return -1 (EPERM) in this sandbox, 8 on an unrestricted host.
  timeout 10 ./out/udp_probe | head -6 || true
fi

$L build out/gossip $CRYPTO $GOSSIP prog/gossip/gossip.lean >/dev/null 2>&1 \
  || { echo "FAIL build gossip"; fail=1; }
if [ -x out/gossip ]; then
  out=$(timeout 30 ./out/gossip loopback)
  echo "$out"
  echo "$out" | grep -q "LOOPBACK PASS" && echo "PASS gossip loopback" || { echo "FAIL gossip loopback"; fail=1; }
fi
exit $fail
