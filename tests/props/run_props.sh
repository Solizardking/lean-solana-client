#!/usr/bin/env bash
# Property/regression suite for historically fixed bugs — see BUG-LEDGER.md.
# Pure computation only (no sockets; this sandbox blocks unconnected UDP).
# Builds with ./.lake/build/bin/lsc in the house idiom of tests/run_*.sh.
set -u; cd "$(dirname "$0")/../.."; L=./.lake/build/bin/lsc; fail=0
export PATH="$HOME/.elan/bin:$PATH"   # lsc shells out to `lean`
mkdir -p out

python3 scripts/gen_sha2.py >/dev/null; python3 scripts/gen_ed25519.py >/dev/null

ED="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean"
QUIC="$ED prog/crypto/x25519.lean prog/crypto/aesgcm.lean prog/crypto/hkdf.lean prog/net/sys.lean prog/quic/proto.lean prog/quic/cert_gen.lean prog/quic/client.lean"

check() { # name, output — require every PASS line good and total_bad=0
  local name="$1" out="$2"
  echo "$out"
  if echo "$out" | grep -q "^FAIL " || ! echo "$out" | grep -q "total_bad=0"; then
    echo "FAIL $name"; fail=1
  else
    echo "PASS $name (all properties, total_bad=0)"
  fi
}

# ── QUIC parser hardening (7623448) + PTO rearm (fc3f20a) ──────────────
$L build out/props_quic $QUIC tests/props/quic_props.lean >/dev/null 2>&1 \
  || { echo "FAIL build props_quic"; fail=1; }
[ -x out/props_quic ] && check "props_quic" "$(timeout 120 ./out/props_quic; echo rc=$?)"

# ── ed25519 verifyStrict property sweep (0d5f9c0) ──────────────────────
$L build out/props_edstrict $ED tests/props/ed_strict_props.lean >/dev/null 2>&1 \
  || { echo "FAIL build props_edstrict"; fail=1; }
[ -x out/props_edstrict ] && check "props_edstrict" "$(timeout 120 ./out/props_edstrict; echo rc=$?)"

# ── compiler: syscall clobber (d2d7444) + RA folded base (3228e73) ─────
for mode in "" "--no-ra"; do
  $L build $mode out/props_compiler prog/pp_lib.lean prog/crypto/util.lean tests/props/compiler_props.lean >/dev/null 2>&1 \
    || { echo "FAIL build props_compiler ${mode:-default}"; fail=1; continue; }
  check "props_compiler ${mode:-default}" "$(timeout 60 ./out/props_compiler; echo rc=$?)"
done

# ── effect checker join-point token (59539e6): positive + negative ─────
$L build out/props_jmp_ok tests/props/effects_jmp_ok.lean >/dev/null 2>&1 \
  || { echo "FAIL build effects_jmp_ok (must be accepted)"; fail=1; }
if [ -x out/props_jmp_ok ]; then
  got=$(./out/props_jmp_ok)
  want=$'A\nB\nC\nC'
  if [ "$got" == "$want" ]; then echo "PASS effects_jmp_ok (accepted; stdout = A,B,C,C)"
  else echo "FAIL effects_jmp_ok: got [$got]"; fail=1; fi
fi
if out=$($L build out/props_jmp_bad tests/props/effects_jmp_bad.lean 2>&1); then
  echo "FAIL effects_jmp_bad was accepted (checker must reject)"; fail=1
else
  echo "PASS effects_jmp_bad rejected: $(echo "$out" | grep -m1 'effect-safety' || echo "$out" | head -1)"
fi

# ── split ELF W^X (065bbe9): no LOAD segment may be RWE ────────────────
if [ -x out/props_jmp_ok ]; then
  if readelf -lW out/props_jmp_ok | grep -E "LOAD" | grep -q "RWE"; then
    echo "FAIL split-ELF: an RWE LOAD segment exists"; fail=1
  else
    echo "PASS split-ELF: no RWE LOAD segment ($(readelf -lW out/props_jmp_ok | grep -c LOAD) LOAD segments)"
  fi
fi

exit $fail
