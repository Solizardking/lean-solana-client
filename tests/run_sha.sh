#!/usr/bin/env bash
# SHA-256 / SHA-512: FIPS 180-4 example vectors (incl. empty, "abc", 1M 'a'),
# plus every length 0..300 cross-checked against Python's hashlib (reference only, not linked).
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
SRC="prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean"
python3 scripts/gen_sha2.py >/dev/null
cat > /tmp/lsc_sha_expected.txt <<'EXP'
sha256 empty e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
sha256 abc ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
sha256 448 248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1
sha256 896 cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1
sha512 empty cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e
sha512 abc ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f
sha512 448 204a8fc6dda82f0a0ced7beb8e08a41657c16ef468b228a8279be331a703c33596fd15c13b1b07f9aa1d3bea57789ca031ad85c7a71dd70354ec631238ca3445
sha512 896 8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909
sha256 million_a cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0
sha512 million_a e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973ebde0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b
sha256s abc ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
sha256n abc ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
sha256s 896 cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1
sha256n 896 cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1
sha256s million_a cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0
sha256n million_a cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0
EXP
for mode in "" "--no-ra" "--no-inline"; do
  $L build $mode out/shav $SRC tests/crypto/sha_vectors.lean >/dev/null 2>&1 || { echo "FAIL build vectors $mode"; fail=1; continue; }
  if diff <(./out/shav) /tmp/lsc_sha_expected.txt >/dev/null; then echo "PASS sha FIPS vectors ${mode:-default} (16/16, incl. forced scalar + forced SHA-NI)"; else echo "FAIL sha FIPS vectors ${mode:-default}"; fail=1; fi
done
$L build out/shasweep $SRC tests/crypto/sha_sweep.lean >/dev/null 2>&1 || { echo "FAIL build sweep"; exit 1; }
python3 - <<'PY' > /tmp/lsc_sha_sweep_expected.txt
import hashlib
buf = bytes(((i*31+7) & 255) for i in range(400))
for n in range(301):
    print(hashlib.sha256(buf[:n]).hexdigest()); print(hashlib.sha512(buf[:n]).hexdigest())
PY
if diff <(./out/shasweep) /tmp/lsc_sha_sweep_expected.txt >/dev/null; then echo "PASS sha256+sha512 lengths 0..300 vs hashlib (602/602)"; else echo "FAIL sweep"; fail=1; fi
# AVX2 8-way multi-buffer SHA-256: 11 lengths x 8 lanes vs hashlib
python3 scripts/gen_sha256x8.py >/dev/null
X8="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/sha256x8_gen.lean prog/crypto/sha256x8.lean"
python3 - <<'PY' > /tmp/lsc_x8_expected.txt
import hashlib
buf = bytes(((i*31+7) & 255) for i in range(200000))
for n in [0,1,55,56,63,64,65,119,120,1000,100000]:
    for i in range(8): print(hashlib.sha256(buf[7*i:7*i+n]).hexdigest())
PY
for mode in "" "--no-ra"; do
  $L build $mode out/shax8 $X8 tests/crypto/sha_x8.lean >/dev/null 2>&1 || { echo "FAIL build x8 $mode"; fail=1; continue; }
  if diff <(./out/shax8) /tmp/lsc_x8_expected.txt >/dev/null; then echo "PASS sha256 AVX2 8-way ${mode:-default} (88/88)"; else echo "FAIL sha256 x8 ${mode:-default}"; fail=1; fi
done
exit $fail
