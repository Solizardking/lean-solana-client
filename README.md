# lean-solana-client

**A Solana client in pure Lean 4, compiled by its own dependency-free Lean ⇒ x86-64 compiler (`lsc`), with raw futex IPC.**

> “A lean Solana client would be easy to build if you build your own no-dependencies Lean ⇒ machine compiler and just use a raw low-level futex for IPC.”
>
> — toly (@toly), [x.com/toly/status/2125996862952083828](https://x.com/toly/status/2125996862952083828), Nov 26, 2026

This repo tests that thesis phase by phase, with real measurements. It's built by [@0rdlibrary](https://x.com/0rdlibrary) as a response to toly's post.

## Progress

| Phase | Scope | Status |
|---|---|---|
| **P0** | Own backend: Lean IR → x86-64 → static ELF, tiny Lean runtime, futex SPSC ring ping-pong | ✅ done ([PHASE0.md](PHASE0.md)) |
| **P0.5** | Effect checker, register allocation, inlining, closures, Array/ByteArray, W^X ELF, streaming at C speed | ✅ done ([PHASE05.md](PHASE05.md)) |
| **P1** | SHA-256 / SHA-512 / ed25519 on ByteArray, SIMD intrinsics, crypto benchmarks | 🚧 in progress ([PHASE1.md](PHASE1.md)) |
| P2 | QUIC + TLS 1.3 (send transactions to the leader TPU) | ⏳ pending |
| P3 | Gossip, shreds, erasure coding | ⏳ pending |
| P4 | Replay, SVM, accounts DB | ⏳ pending |
| P5 | Voting / consensus | ⏳ pending |

![Claim status](visuals/claim-proof.png)
*The thesis, claim by claim: what is proven so far and what is still pending.*

![Phase 0](visuals/phase0.png)
*Phase 0: the first pure-Lean futex ping-pong compiled by lsc.*

![Phase 0.5 before/after](visuals/phase05-before-after.png)
*Phase 0.5: register allocation, inlining and the stream fixes vs Phase 0 and a gcc -O2 C baseline.*

## How it works

```mermaid
flowchart LR
  A[Lean 4 source<br/>prog/*.lean + rt/*.lean] --> B[Lean frontend<br/>elaboration only]
  B --> C[Lean IR<br/>λRC / IR.Decl]
  C --> D[lsc: effect checker<br/>LCNF + IR token chains]
  D --> E[lsc: inliner]
  E --> F[lsc: linear-scan<br/>register allocation]
  F --> G[lsc: codegen<br/>+ intrinsics]
  G --> H[x86-64 encoder<br/>Lsc/X64.lean]
  H --> I[ELF writer<br/>static, R-X / RW]
```

Lean is used only as a frontend. Everything after the IR is written in Lean (`Lsc/`), so there's no C compiler, no `lean -c`, no libc and no assembler in the output path. The runtime (bump allocator, arrays, process start) is written in Lean on top of the intrinsics (`rt/Runtime.lean`).

**Futex SPSC ring** (`prog/pp_lib.lean`), shared memory between two processes:

```mermaid
flowchart LR
  P[Producer] -- "store slot, store head" --> R
  subgraph R[shared ring, 128 B lines]
    H[head @0] --- T[tail @128] --- W[waiting @256] --- PC[producer's cached tail @384] --- CC[consumer's cached head @512] --- S[slots @640 ×1024]
  end
  R -- "load head (only when cache says empty)" --> C[Consumer]
  C -- "store tail" --> R
  P -. "FUTEX_WAKE if waiting" .-> C
  C -. "FUTEX_WAIT on head" .-> R
```

Busy-poll, pure-futex and hybrid (spin, then sleep) modes are all supported. A Dekker-style `mfence` handshake on `waiting` prevents lost wakeups.

## Benchmarks (real numbers)

Two processes on separate cores of an 8 vCPU Xeon VM (Linux 6.12). Ranges are min–max over repeated interleaved runs. The machine shares its host with other workloads, so expect noise. Raw output is in `evidence/`.

| Metric | Phase 0 | **P0.5 final** | gcc -O2 C baseline |
|---|---|---|---|
| Stream, busy-poll (ns/msg) | 84–97 | **17–29** | 18–42 |
| Ping-pong RTT p50, busy-poll | 678–681 ns | **521–552 ns** | 532–568 ns |
| Ping-pong round trips/s, busy-poll | 1.38–1.41 M | **1.65–1.78 M** | 1.67–1.80 M |
| Ping-pong RTT p50, hybrid | 643–715 ns | **479–600 ns** | — |
| Ping-pong RTT p50, futex only | 7.4–7.8 µs | **7.0–7.4 µs** | — |
| Binary | static, no libc | static, no libc, 28 KB, no RWX | static (gcc) |

**Caveat:** the C baseline (`evidence/c-baseline-throwaway/pp.c`, comparison only, never linked) does **not** use cached head/tail indices, which lsc's ring does. A C ring with the same trick would likely be faster. Earlier, under different machine conditions, the same C binary measured 6.6–9 ns/msg on the stream test.

## Intrinsics

Effectful intrinsics take and return a `UInt64` sequencing token, and the effect checker enforces the chain (`rt/Intrinsics.lean`):

`syscall6` · `load8/16/32/64` · `store8/16/32/64` · `xadd64` · `xchg64` · `cas64` · `mfence` · `pause` · `rdtsc` · `futexWait` · `futexWake` · `writeStr`. The pure ones are `after` (token join) and `globals` (the bss base).

## Supported / unsupported

**Supported:** `UInt8/16/32/64`, `USize`, `Bool`, small `Nat` (tagged, < 2^62), structures and inductives (ctor/proj/sproj/case), self tail calls compiled to loops, join points, closures (`pap`/`ap` with exact, under- and over-application), `Array` and `ByteArray` (persistent, O(1) for linear use), string literals, and `--no-ra`/`--no-inline` modes.

**Not yet:** bignum `Nat`, reference counting/GC (the arena is never freed), `Float`, `String` operations beyond literals, multi-module imports (sources are concatenated), mutual tail calls, and the Lean panic runtime (panics trap with `ud2`).

## Limits (honest)

- Memory is a 16 GiB `MAP_NORESERVE` bump arena with no free. Each array update allocates a 48 B version handle (~45 ns/op).
- `Nat` overflow past 2^62 traps instead of promoting to a bignum.
- The crypto is unaudited and not for real keys (see [SECURITY.md](SECURITY.md)).
- There is no networking yet. Nothing here talks to any Solana cluster.

## Quickstart

```sh
# Lean v4.36.0 via elan (see lean-toolchain), Linux x86-64
lake build
./tests/run_effects.sh && ./tests/run_closures.sh && ./tests/run_arrays.sh
./.lake/build/bin/lsc build out/pingpong prog/pp_lib.lean prog/pingpong.lean && ./out/pingpong
./.lake/build/bin/lsc build out/stream   prog/pp_lib.lean prog/stream.lean   && ./out/stream
file out/pingpong   # ELF 64-bit LSB executable, statically linked
```

`lsc dump <files>` prints the Lean IR; `lsc build [--no-ra|--no-inline] <out> <files…>` writes the ELF plus `<out>.map` (a symbol map for `perf`).

## Layout

| Path | What |
|---|---|
| `Main.lean` | `lsc` driver: frontend → checks → inline → codegen → ELF |
| `Lsc/X64.lean` | x86-64 instruction encoder and label resolution |
| `Lsc/Codegen.lean` | IR → machine code, builtins, intrinsics, closures, `apply` |
| `Lsc/RegAlloc.lean` | linear-scan register allocator |
| `Lsc/Inline.lean` | IR-level inliner using join points |
| `Lsc/Effects.lean` | token-chain effect checker (LCNF + IR) |
| `Lsc/Elf.lean` | static ELF writer (R-X text, RW bss) |
| `rt/` | intrinsic declarations and the Lean runtime (allocator, arrays, start) |
| `prog/` | ring library, ping-pong, stream, and micro-benchmarks |
| `tests/` | effect, closure and array tests |
| `evidence/` | raw benchmark output, strace, and the throwaway C baseline |
| `visuals/`, `scripts/visuals/` | charts, plus the script that regenerates the claim chart |

## Roadmap

1. **P1:** SHA-256/512 and ed25519 sign/verify (RFC 8032), SIMD intrinsics (SSE2/AVX2), and crypto benchmarks against reference implementations.
2. Memory: uniqueness/region policy, then RC, so linear updates stop allocating.
3. **P2:** QUIC + TLS 1.3 over raw sockets (syscall intrinsics), enough to submit a transaction.
4. **P3–P5:** gossip, shreds and erasure coding, replay/SVM/accounts DB, voting. This is the real test of “easy”.

## Design rules

- Neither gcc nor the Lean C backend is ever in the output path. gcc builds only throwaway comparison baselines.
- Pure Lean only: no assembly files and no C stubs. Syscalls, atomics, fences, futex and SIMD are compiler intrinsics.
- Effects are explicit tokens, checked before codegen.
- Report real numbers only, as ranges, with the raw output committed.

## Docs

[RESEARCH.md](RESEARCH.md) (feasibility) · [PHASE0.md](PHASE0.md) · [PHASE05.md](PHASE05.md) · [PHASE1.md](PHASE1.md) · [CONTRIBUTING.md](CONTRIBUTING.md) · [SECURITY.md](SECURITY.md) · [LICENSE](LICENSE) (MIT)
