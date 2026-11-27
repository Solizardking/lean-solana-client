#!/usr/bin/env bash
# QUIC v1 packet protection vs RFC 9001 Appendix A.1-A.3, extracted from the RFC text itself
# (fetched to /workspace/rfc or $RFC9001): Initial secrets, keys, iv, hp; client Initial
# protected byte-for-byte; server Initial protected and unprotected; tampered packet rejected.
set -u; cd "$(dirname "$0")/.."; L=./.lake/build/bin/lsc; fail=0
RFC=${RFC9001:-/workspace/rfc/rfc9001.txt}
[ -f "$RFC" ] || { mkdir -p "$(dirname "$RFC")"; curl -sS -o "$RFC" https://www.rfc-editor.org/rfc/rfc9001.txt; }
python3 scripts/gen_sha2.py >/dev/null
Q="prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/aesgcm.lean prog/crypto/hkdf.lean prog/quic/proto.lean"
python3 scripts/rfc9001_vectors.py "$RFC" /tmp/lsc_q_exp.txt > /tmp/lsc_q.bin
for mode in "" "--no-ra" "--no-inline"; do
  $L build $mode out/q9001 $Q tests/quic/rfc9001.lean >/dev/null 2>&1 || { echo "FAIL build rfc9001 ${mode:-default}"; fail=1; continue; }
  if diff <(./out/q9001 < /tmp/lsc_q.bin) /tmp/lsc_q_exp.txt >/dev/null; then echo "PASS RFC 9001 A.1-A.3 ${mode:-default} (16/16 lines)"; else echo "FAIL RFC 9001 ${mode:-default}"; fail=1; fi
done
exit $fail
