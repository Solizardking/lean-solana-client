# Phase 1: crypto in pure Lean

*Measured Nov 26, 2026 on an 8 vCPU Xeon VM (Linux 6.12; AVX2, BMI2 and SHA-NI available) that shares its host with other workloads, so timing noise is high. Numbers are ranges over repeated interleaved runs, pinned to one core. Raw output is in `evidence/p1/`.*

Everything below is compiled by `lsc`: pure Lean plus compiler intrinsics. There are no C stubs, no `.s` files and no gcc in the output path. Reference implementations (openssl, Python hashlib, PyNaCl/libsodium) were run back to back as **references and test oracles only**. Nothing links them.

## Status
| # | Step | Status | Commit |
|---|---|---|---|
| 1 | SHA-256 / SHA-512 on raw memory and `ByteArray` | **done**: FIPS 180-4 vectors pass | `5532b42` |
| 2 | ed25519 keygen, sign and verify (RFC 8032) | **done**: all §7.1 vectors pass, tampering rejected | `3228e73` |
| 3 | SIMD intrinsics (AVX2/SSE, VEX-encoded), used for 8-way multi-buffer SHA-256 | **done** (scope below) | `fadb577` |
| 4 | Benchmarks vs references | **done** | `9d3a562`, this commit |
| 5 | Memory reclaim for crypto loops | **worked around**: per-op arena mark/reset (documented below) | `9d3a562` |

## Results
| Metric | lsc scalar | lsc SIMD (AVX2) | Reference, same machine |
|---|---|---|---|
| SHA-256 throughput | **113–130 MB/s** | **301–338 MB/s** aggregate (8 messages in parallel) | openssl 1,867–1,878 MB/s (SHA-NI); hashlib 1,871 MB/s |
| SHA-512 throughput | **150–164 MB/s** | — | openssl 830–836 MB/s; hashlib 843 MB/s |
| ed25519 verify | **2,892–3,007 /s** | — | openssl 11,016–11,447 /s; libsodium 22,174–23,612 /s |
| ed25519 sign | **2,488–2,608 /s** | — | openssl 27,530–30,773 /s; libsodium 57,759–60,321 /s |
| Arena bytes per op | verify 393,680 B; sign 505,568 B | | |

MB/s is 10^6 bytes/s. SHA throughput is measured over 64 MiB, and ed25519 over 2,000 operations on RFC 8032 test 2 (1-byte message).

**Reading the numbers:** correctness is complete. Speed trails tuned C:
- **SHA-256:** about 14× behind openssl, mostly because openssl uses the SHA-NI instructions. The AVX2 8-way path closes 2.6× of that for batch workloads.
- **SHA-512:** about 5.3× behind openssl.
- **ed25519 verify:** about 3.7× behind openssl and 7.6× behind libsodium.
- **ed25519 sign:** 11–23× behind, because lsc signs with a plain constant-time ladder and no precomputed base-point tables.

## Correctness tests
- `tests/run_sha.sh`:
  - FIPS 180-4 examples for both SHA-256 and SHA-512: empty input, `"abc"`, the 448-bit and 896-bit messages, and 1,000,000 × `'a'` (through the `ByteArray` wrapper). 10/10 pass in default, `--no-ra` and `--no-inline` modes.
  - Every length 0..300 for both hashes, against hashlib (602/602).
  - AVX2 8-way SHA-256: 11 lengths × 8 lanes against hashlib (88/88).
- `tests/run_ed25519.sh`:
  - All 5 RFC 8032 §7.1 vectors (TEST 1, 2, 3, 1024, SHA(abc)): public key, signature and verify must match, and a tampered R, tampered S or tampered message must be rejected. 5/5 pass in all 3 modes.
  - 200 seeded random keys and messages cross-checked against libsodium as the oracle.
  - 20 malleated signatures (S + L) are rejected.

## Design
- **SHA-2:**
  - `scripts/gen_sha2.py` generates fully unrolled compression functions. Round constants are recomputed from the cube roots of primes, as FIPS 180-4 defines them.
  - New pure intrinsics are `bswap32/64` and `rotr32/64`, each a single instruction.
  - `strData`/`strLen` expose literal bytes. `bytesPtr`/`bytesAlloc` (effectful) bridge `ByteArray` to raw memory.
- **Field GF(2^255−19):**
  - 5 × 51-bit limbs (`scripts/gen_ed25519.py`): a schoolbook multiply with 128-bit column sums, using the new pure `mulHi` intrinsic (`mul` → rdx).
  - Carries are computed with bit logic, never with compares or branches.
  - Inversion and the square-root power use the standard 2^250−1 addition chain.
- **Group:** extended twisted Edwards coordinates with the RFC 8032 §5.1.4 add/double formulas, and §5.1.3 decoding (rejects non-canonical y and invalid points).
- **Scalars mod L:**
  - 512→253-bit reduction by 512 constant-time shift-and-subtract steps (masked select).
  - The 256×256 product comes from a generated `mulAdd256`.
  - Verify rejects S ≥ L.
- **Verify:** cofactorless, checking `encode([S]B − [k]A) == R` with a variable-time Straus double-scalar loop.
- **SIMD intrinsics** (`rt/Intrinsics.lean`, VEX encoder in `Lsc/X64.lean`):
  - Instructions: `vload/vstore` (256-bit) and `vload128/vstore128`, `vbcast32`, `vadd32/64`, `vadd32m` (memory operand), `vxor/vand/vor/vandn`, `vshufb`, `vsrl32/vsll32/vsrl64/vsll64`.
  - Operands are the vector registers v0–v15, given as literals. Vector registers are machine state, so every op is token-threaded and the effect checker orders them.
  - `scripts/gen_sha256x8.py` emits the 8-lane SHA-256 with register renaming per round (no moves).
  - The binary contains real VEX instructions: 600 `vpaddd`, 672 `vpsrld`, and so on (`evidence/p1/avx2_instr_counts_shax8.txt`).

## Timing (constant-time) notes
- **Branch-free (secret inputs):** the secret-dependent paths are seed expansion (SHA-512), clamping, [a]B for the public key, [r]B, k·a + r, and the reduction mod L. They are written without data-dependent branches or memory indices:
  - Field and scalar arithmetic use only add, sub, and/or/xor, shifts and `mul`.
  - Scalar multiplication is a fixed 256-iteration double-and-add-always ladder with a masked select (`geSel`). Its loop counter and the bit index are public.
  - `freeze`, `feEq`, the carry and borrow chains and `redL` are branch-free.
  - SHA-2 has no data-dependent branches. Its padding depends only on the length, which is public.
- **Variable-time (by design, public data only):** `verify`, `geDecode`, `straus` (adds depend on bits of S and k, both public), the `S < L` check (`ltL`) and the early rejects.
- **Not yet done:** there's no dudect-style timing test, and no machine-code audit for compiler-introduced branches. lsc lowers Lean `if` to branches, so secret-path code deliberately contains no `if` on secret values, but nothing enforces that automatically yet. Until it's audited, treat the code as **not constant-time-certified**. See `SECURITY.md`.

## Memory reclaim (step 5)
lsc has no RC or free yet. One verify allocates 394 KB and one sign 506 KB of field-element and point objects in the bump arena, so 10k verifies would use about 3.9 GB. The benchmark loops therefore use `CU.arenaMark` / `CU.arenaReset`, which rewind the bump pointer after each operation whose heap results are dead (the 0/1 result and output bytes live in caller memory). This is sound only around code whose results aren't heap objects; the proper fix is uniqueness/region inference or RC (see the README roadmap). The tests don't need it.

## Where P1 stops (honest scope)
- SIMD is used only for batch SHA-256. It isn't used yet in SHA-512 (a 4-way AVX2 version is the obvious next step), the field multiply, or batch verification.
- No SHA-NI (`sha256rnds2` etc.) intrinsics yet, even though the CPU has them. That's the main gap to openssl's single-stream SHA-256.
- No `mulx`/`adx`: `mulHi` uses the classic `mul`, which suffices. A 4×64 radix with mulx/adcx/adox is a later optimisation.
- Signing uses no precomputed fixed-base tables. A constant-time windowed table would give roughly 4–8× faster signing.

## Reproduce
```
lake build
./tests/run_sha.sh && ./tests/run_ed25519.sh
./.lake/build/bin/lsc build out/bench_sha prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha2.lean prog/crypto/bench_sha.lean && ./out/bench_sha
./.lake/build/bin/lsc build out/bench_x8 prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha2.lean prog/crypto/sha256x8_gen.lean prog/crypto/sha256x8.lean prog/crypto/bench_x8.lean && ./out/bench_x8
python3 scripts/ed_vectors_bin.py | head -c 137 > ed1.bin
./.lake/build/bin/lsc build out/bench_ed prog/pp_lib.lean prog/crypto/util.lean prog/crypto/sha2_compress.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean prog/crypto/ed25519.lean prog/crypto/bench_ed.lean && ./out/bench_ed < ed1.bin
```
