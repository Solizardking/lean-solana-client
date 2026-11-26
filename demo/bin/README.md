# Prebuilt lsc binaries for the cloud demo

`live_ring` and `live_crypto` are static x86-64 ELFs (no libc, no interpreter) produced by `lsc`
from `demo/prog/*.lean` and the libraries under `prog/`. They exist so the Railway image doesn't
need the 3 GB Lean toolchain. lsc output is deterministic: `./demo/run.sh` rebuilds them into
`out/`, and `demo/bin/refresh.sh` rebuilds them and copies them here. Check that the bytes match
with `sha256sum -c SHA256SUMS`. `live_crypto` needs AVX2 for the 8-way SHA-256 row; the server
hides that row on CPUs without AVX2.
