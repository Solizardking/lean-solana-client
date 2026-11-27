# Competitive teardown: MidTermDev/lean-Solana-client

Both projects start from the same idea, toly's remark that a lean Solana client is easy to build if you write your own dependency-free Lean-to-machine-code compiler and use a raw futex for IPC. This page compares the two honestly. It covers what each one does, what we measured, and where we go next.

- **Theirs:** https://github.com/MidTermDev/lean-Solana-client at `3fb507c636c1fe2e51c5d857545971cc4d78c212` (2026-11-26 14:01 EST, 5 commits), MIT, © 2026 MidTermDev.
- **Ours:** this repo at `9d9a6bc`. Benchmarks were built with the `lsc` binary in the working tree at that time.
- **Method:** both were run on the same box in the same session, interleaved over 5 rounds, pinned to the same CPUs (2, plus 4 for the peer process). The box is a shared VM that was under load (load average 16 falling to 5), so the numbers below are medians with ranges. Raw output is in `evidence/competitive/`.
- **Code reuse:** none. We read their code and ran it. Nothing of theirs is copied into this repo. The harness programs in `evidence/competitive/mtd_harness/` are our own code, written against their public API.

> **Update (Nov 27, 2026):** this teardown is a snapshot at `9d9a6bc`; its body is unchanged. Since then, item B3 below has partly landed on our side: `lsc` gained runtime CPUID dispatch plus a SHA-NI SHA-256 path (≈590–620 MB/s on the live demo host, ≈5.4× its scalar row there; openssl still ≈3.2× ahead), an AVX-512-IFMA ed25519 field multiply (limb-exact vs the scalar multiply and dispatched, but single-op verify at parity-to-behind — batched verification, B5, remains the follow-up), and a VAES AES-128-GCM path (GHASH still serial). The gap-matrix SIMD row now also covers SHA-NI, AVX-512 and VAES on our side; theirs is unchanged. Details: PHASE1.md's SIMD section and `evidence/simd/`.

## 1. Teardown (evidence is file:line in their repo)

| Area | What they have |
|---|---|
| Toolchain | `leanc` is about 5,800 lines of **freestanding C** (`leanc/*.c`). It has its own lexer, parser and elaborator for a Lean *subset*, plus `live.c` ownership analysis and `gen.c` x86-64 encoding and ELF writing. The compiler binary is 143 KB, static, with 0 undefined symbols (`Makefile:37-41`, verified with `nm -u`). A prebuilt seed lives at `bootstrap/leanc`. `make verify-seed` gives byte-identical output, and we reproduced that with gcc 14. Building needs no C compiler, but changing the compiler does. Programs are not compiled through Lean's C backend, libc, assembler or linker. |
| Lean frontend | It is **not** Lean's frontend. `theorem`, `instance`, `axiom` and similar commands are *skipped textually* (`leanc/parse.c:973-979`). It rejects function types (`elab.c:254`), lambdas (`parse.c:356`), implicit and instance binders (`parse.c:790`), and partial application (`elab.c:963`). Separately, `lake build` type-checks the same files with official Lean (`lakefile.toml`). |
| Codegen | Deliberately simple: "no register allocator", every value lives in the stack frame, and results go through rax (`gen.c:3-11`). Reference counting is driven by last-use move analysis (`live.c:1-12`). `Nat` is a 64-bit word that traps on overflow (`rt/Rt.lean:115`). Intrinsics: syscall, loads and stores, rep movsb/stosb/cmpsb, cas32/64, xadd64, xchg32, pause, rdtsc (`rt/Rt.lean:24-50`). There is no SIMD and no AES or carry-less-multiply instructions. |
| Runtime | Written in Lean (`rt/Rt.lean`, 565 lines): a free-list allocator over mmap, arrays, strings, printing, panics. Programs use ordinary `def main : IO Unit` code with do-notation, `for`, `s!`, structures and multiple modules. |
| IPC | SPSC rings in `MAP_SHARED` memory with one futex word per waiter, using a Dekker-style sleep/notify handshake (`lib/Ipc.lean:15-33, 40-70`). `push` does a rep-movsb copy and one `lock xadd` (`Ipc.lean:99-115`). `pop` **allocates a fresh ByteArray per message** (`Ipc.lean:117-130`). There are no cached indices and no spin phase: `recv` pops once and then sleeps (`Ipc.lean:146-155`). Futex calls are raw syscall 202 (`lib/Sys.lean:172-182`). |
| Solana parts | **Gossip spy only** (`README.md:412`). It has its own DNS stub (`lib/Net/Dns.lean`), IP-echo, ping/pong, signed pull requests with a bloom filter (`lib/Solana/Gossip.lean:10-23, 81-110`), and CRDS parsing for all record kinds with ContactInfo and SnapshotHashes decoded (`lib/Solana/Crds.lean:22-44, 93`). Ed25519 is checked on every record. Tiles are net-rx → verify×N → gossip → net-tx, plus http (`client/Layout.lean:5-19`). Output is a TUI, `--json`, and Prometheus `/metrics`. It listens only and does not serve pulls or push (`README.md:413`). |
| Not present | Turbine, repair, shreds, Reed–Solomon, TPU/QUIC, TLS, SVM/sBPF, ledger, accounts-db, PoH, Tower/Alpenglow, RPC (`README.md:412`). |
| Crypto | SHA-256, SHA-512, and Ed25519 using a 10×26-bit field (`lib/Crypto/Ed25519.lean:43-213`). Verify rejects non-canonical S **and small-order A/R** (`Ed25519.lean:494-512`), in the style of dalek's `verify_strict`. **Sign is variable-time**: it branches on secret nibbles and indexes tables by them (`Ed25519.lean:410-418`, `README.md:419`). |
| Proofs | **None.** There is no `theorem` in any `.lean` file, and the FAQ says assurance comes from differential testing (`README.md:433-434`). |
| Tests | 11 programs whose output is diffed against official-Lean output (`tests/run.sh`). They include SHA at lengths 0..300, RFC 8032, and a fuzz test that sends 16k corrupted records at the wire parsers. CI builds with `CC=/bin/false`, runs verify-seed under gcc and clang, and runs the oracle (`.github/workflows/ci.yml`). **Box results:** 11/11 pass, and `lake build` plus `--oracle` also give 11/11 with "official Lean agrees". |
| Perf claims | ed25519 about 2,950/s, SHA-256 about 72 MB/s, 200k ring messages in 0.16 s, 180 KB binary, about 40 ms build (`README.md:370-382`). On our box SHA-256 was *faster* than their claim (88 MB/s) and ed25519 verify was 3.4k/s. |
| Not verified by us | The mainnet gossip run. The box's DNS returns a sinkhole address (198.18.0.1), so the IP-echo step fails (`mtd_mainnet_20s.stderr`). Their dashboard numbers (4,005 nodes, 40k signatures) are their claim, not something we reproduced. |

## 2. Benchmarks (same box, same session, 5 interleaved rounds, median [range])

| Workload | Ours (lsc) | Theirs (leanc) | Who's ahead |
|---|---|---|---|
| SHA-256, 4×16 MiB, scalar | **135.6** [110–137] MB/s | 88 [88–89] MB/s | ours 1.5× |
| SHA-256, AVX2 8-way (multi-buffer) | **344.6** [335–349] MB/s | — (no SIMD) | ours 3.9× |
| SHA-512 | **163.4** [162–165] MB/s | 142 [141–144] MB/s | ours 1.15× |
| ed25519 verify (RFC 8032 test 1) | 3,142 [3,121–3,172]/s | **3,417** [3,387–3,482]/s | **theirs 1.09×** |
| ed25519 sign | 2,679 [2,632–2,690]/s, constant-time ladder | **4,594** [4,572–4,658]/s, variable-time | **theirs 1.7×**, but theirs leaks timing on secret keys |
| Ping-pong, busy-poll, round trips/s | **1.82 M** [0.65–1.90 M], p50 503–574 ns | 1.30 M [1.23–1.36 M], mean RTT 735–812 ns | ours 1.4× |
| Ping-pong, futex-only, round trips/s | 134 k [82–138 k] | 130 k [120–134 k] | tie (within noise) |
| Ping-pong, hybrid spin-then-futex | **1.88 M** [1.65–1.90 M] | — (no spin mode) | ours |
| Stream, busy-poll, ns/msg | **21.6** [20.8–30.6] | 182.3 [177.9–193.2] | ours 8.4× |
| Stream, futex-only, ns/msg | 331 [292–432] | **217** [169–292] | **theirs 1.5×** |
| Stream, our hybrid vs their best mode | **157** [151–167] | 169–292 (futex mode) | ours, slightly |
| Compile time | 0.52 s (ping-pong), 3.1–3.9 s (ed25519) | **20–27 ms (whole client)** | **theirs, 20–150×** |
| Compiler binary | 239 MB, dynamic, glibc (lake-built, embeds the Lean frontend) | **143 KB, static, freestanding** | **theirs** |
| Output binaries | static, no libc, R-X/RW with no RWX: ping-pong 28 KB, sha 86 KB, ed 106 KB | static, no libc, no RWX: ipc 21.5 KB, sha 25 KB, ed 50 KB, full client 182 KB | theirs smaller |
| Runtime dependencies | none | none | tie |

Notes on fairness:

- Their ring messages are a length plus a tag in a slot, and every pop allocates a ByteArray. Ours are 8-byte words in a ring with cached indices. That is each project's shipped API, so the stream gap measures design as well as codegen.
- The ed25519 runs used the same key and message (RFC 8032 test 1) and 2,000 operations each. Our numbers include the per-operation arena mark and reset.
- openssl on the same box, for scale: SHA-256 1,729 MB/s (SHA-NI), SHA-512 765 MB/s.

## 3. Gap matrix

| Capability | Ours | Theirs |
|---|---|---|
| Talks to a live Solana cluster | ✗ | ✓ gossip spy (their claim; we couldn't reach the network) |
| Full Lean via the official elaborator (type classes, monads, higher-order functions, closures `pap`/`ap`) | ✓ consumes Lean IR | ✗ first-order subset, own C frontend |
| "Code you prove = code you compile" (one frontend) | ✓ | ✗ two frontends; proofs and instances are skipped textually |
| Compiler written in Lean (its properties can be stated and proved) | ✓ `Lsc/*.lean` | ✗ C |
| Self-hosted compiler | ✗ (needs the Lean toolchain) | ✗ (needs C to change it) |
| Register allocator and inliner | ✓ linear scan, IR inliner | ✗ by design |
| SIMD, AES-NI, PCLMULQDQ, mulHi intrinsics | ✓ | ✗ |
| Effect-ordering checker for intrinsics | ✓ `Lsc/Effects.lean` | ✗ |
| Spin-then-futex hybrid and cached ring indices | ✓ | ✗ |
| Memory reclamation (RC, in-place updates) | ✗ bump arena with no free (`Codegen.lean:431-432,527` ignore IR inc/dec/reset/reuse) | ✓ RC with last-use moves |
| Idiomatic `IO` / do-notation / strings / multi-module imports | ✗ token-threaded `lsc_main`, files concatenated | ✓ |
| Fast, tiny, reproducible compiler (verify-seed) | ✗ | ✓ |
| Differential oracle vs official Lean, fuzzing, CI, release binaries | partial (vectors and Python oracles; no CI or fuzzing) | ✓ |
| Constant-time signing | ✓ (by construction, unaudited) | ✗ |
| ed25519 strict verify (reject small-order A/R) | ✗ (checks S<L and canonical y only) | ✓ |
| TLS 1.3 / QUIC | ✓ P2 steps 1–3: AES-GCM, HKDF, X25519, RFC 9001 packet protection, then a QUIC v1 client with a TLS 1.3 handshake. The interop against aioquic is the claim in commit `cdb4b50`, which this teardown did not re-run. | ✗ |
| Metrics / JSON / Prometheus | live demo dashboard | ✓ built into the client |
| Missing in both | turbine, repair, shreds/Reed–Solomon, TPU QUIC client, SVM/sBPF, accounts-db, ledger, PoH, Tower/Alpenglow, RPC, **any formal proof**, aarch64 |

## 4. Upgrade plan

### A. Adopt from theirs (ideas only, credited to MidTermDev; MIT allows code with the notice, but we reimplement)

1. **Implement the RC that Lean's IR already gives us** (`inc`/`dec`/`reset`/`reuse`/`isShared`, which we currently drop). This is Perceus-style RC with borrow inference and reset/reuse computed by the official compiler, which is stronger than a hand-written liveness pass. It removes the arena-reset workaround and the roughly 394 KB allocated per verify. *About 1–1.5 weeks.* This is P2-blocking, because a long-running QUIC client can't use a bump arena with no free.
2. **IO and EStateM ABI**: compile ordinary `def main : IO Unit` by mapping Lean's world argument to our token, plus `String` ops and real multi-module imports from `.olean`/IR instead of concatenation. *About 1 week.* This enables idiomatic P2 code.
3. **Differential oracle in CI**: run each test under `lean --run` and with `lsc` and diff the outputs, plus a wire-parser fuzzer, GitHub Actions, and release binaries. *2–3 days.*
4. **ed25519 strict verify** (small-order rejection, matching dalek's `verify_strict`) plus vectors. *1 day.* Then close the speed gap: CT fixed-base comb tables for sign, and stop the verify allocation once RC lands (P1.5).
5. **Faster builds**: cache elaborated IR per file, or read `.olean` IR, so we don't re-elaborate. Target under 0.5 s for the crypto programs. *3–5 days.*
6. **Observability**: `--json`, a Prometheus tile, and an atomic-rename snapshot file. *2 days* in P3.
7. **Gossip reference**: their docs map the CRDS and gossip wire layouts. Use them as a cross-check while writing ours in P3 against agave, with credit.

### B. Things ours can do that theirs structurally can't, ranked by leverage

1. **Proofs about the compiled code itself.** Our compiler consumes the same elaborated terms the theorems are about. *P2:* prove the QUIC varint encode/decode round-trip and in-bounds-ness, and that the TLS record and QUIC header parsers never read past the buffer. Theirs skips theorems in a second frontend, so a proof says nothing about what `leanc` emits. *About 1 week for the first proof set.*
2. **Verified codegen properties, in Lean.** Prove `X64.encode` against a small instruction-semantics spec for the subset we emit, prove the ELF writer never emits an RWX segment, and prove `Effects` soundness (intrinsic order preserved). *2–4 weeks, staged.* A 5,800-line C compiler can't do this without external tooling.
3. **Hardware crypto via intrinsics** (we already have AES-NI/PCLMUL; next SHA-NI, then mulx/adx). Targets: about 1.5 GB/s SHA-256 (SHA-NI) and a mulx field for verify. That is about 5–10× beyond their stack-machine codegen. *P1.5, about 1 week.* *(Nov 27: SHA-NI landed at ≈5.4× scalar on the live demo host, short of the 1.5 GB/s target — openssl is still ≈3.2× ahead; the mulx/adx field was superseded by the AVX-512-IFMA multiply. See the update note at the top.)*
4. **TPU QUIC + TLS 1.3 client (P2)**, so we can submit transactions. They have no TLS, AEAD or X25519. Commit `cdb4b50` already reports a handshake and echo against aioquic. *Remaining: about 2–3 weeks.* That covers the Solana TPU specifics (ALPN `solana-tpu`, a self-signed ed25519 client cert bound to the identity, unidirectional streams per transaction) and a test against an agave/Firedancer TPU on testnet.
5. **Batch and SIMD ed25519 verify** (AVX2 multi-scalar), plus SIMD shred hashing. *P3, 2–3 weeks.* Their codegen has no vector registers.
6. **Full-language Lean libraries**: type classes, generic containers and higher-order combinators. This matters for SVM/sBPF interpreter tables, Reed–Solomon over GF(2^8) with generic field code, and Merkle proofs. *P3–P4.*
7. **Formal pieces of consensus.** Write Tower/Alpenglow vote rules as Lean definitions with lockout-safety lemmas, then compile those exact definitions. *P5, research-grade, 4+ weeks.*
8. **Lower-latency IPC as the default**: we keep the hybrid ring (1.88 M round trips/s, 21.6 ns/msg streaming). *Note:* their pop-before-sleep `recv` beats our futex-only mode at streaming (217 vs 331 ns/msg). Adopt a pop-check before `FUTEX_WAIT` in our futex path. *1 day.*

### Where this folds in

- **P2 (now):** A1, A2 and A4, the B8 tweak, B1 for the QUIC/TLS parsers, then B4.
- **P1.5:** B3 and the crypto half of A4.
- **P3, gossip and shreds:** A3, A6, A7, B5, B6. The goal is to match their gossip spy, then go past it into repair and turbine, which neither project has.
- **P4–P5:** B2 (ongoing), B6 (SVM), B7.
