# Competitive evidence (see docs/COMPETITIVE.md)

- `bench_session.txt`: one session with 5 interleaved rounds, ours vs MidTermDev/lean-Solana-client@3fb507c, on the same CPUs.
- `build_sizes.txt`: compile times and binary sizes.
- `mtd_build_test.txt`: their compiler rebuilt from C, the seed check, their test suite, and the official-Lean oracle run.
- `mtd_mainnet_20s.stderr`: the attempt to run their gossip client. The sandbox DNS sinkholes the entrypoints, so we did not verify it.
- `mtd_harness/`: **our** benchmark harness programs, written against their public API (`lib/Ipc.lean`, `lib/Crypto/*`). Compile them with their `leanc -I rt -I lib -I mtd_harness`. Their code is not vendored here.
- `run_all.sh`: the runner. It expects `ours/` (lsc builds of prog/pingpong, prog/crypto/bench_{sha,x8,ed}) and `mtd/` (the compiled harness).
