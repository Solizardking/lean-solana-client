# Prebuilt lsc binaries for the cloud demo

`live_ring`, `live_crypto` and `gossip` are static x86-64 ELFs (no libc, no interpreter) produced
by `lsc` from `demo/prog/*.lean`, `prog/gossip/*.lean` and the libraries under `prog/`. They exist
so the Railway image doesn't need the 3 GB Lean toolchain. lsc output is deterministic:
`./demo/run.sh` rebuilds the live programs into `out/`, and `demo/bin/refresh.sh` rebuilds all
three and copies them here. Check that the bytes match with `sha256sum -c SHA256SUMS`.
`live_crypto` needs AVX2 for the 8-way SHA-256 row; the server hides that row on CPUs without
AVX2. `gossip` is the Phase-3 gossip client (see PHASE3-GOSSIP.md): the demo server runs it
against mainnet and streams its own status lines — no counters are synthesized server-side.
