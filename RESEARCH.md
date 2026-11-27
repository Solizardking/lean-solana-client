# Lean Solana client: feasibility brief

*Feasibility research from Nov 26, 2026, written before any code existed. Several assumptions here (a C/asm stub layer, `lean -c` + gcc) were later dropped in favour of a pure-Lean own emitter with compiler intrinsics; see the README's design rules.*

## Verdict
**Possible for a narrow client, hard for a full one. "Easy" is the wrong premise.** A dependency-free Lean→machine path and futex IPC are both proven, buildable patterns. The real cost is everything a Solana node has to speak and verify: QUIC/TLS 1.3, ed25519 at line rate, shreds/erasure coding, the SVM and the accounts DB. The custom compiler doesn't make any of that smaller.

### Reading "lean"
- **Lean 4 (the reading used here):** "lean => machine compiler" only makes sense if Lean is the source language: you compile Lean 4 code to native code yourself instead of using `leanc` with the hosted runtime.
- **Alternate reading:** "lean" just means a minimal/thin client. That reading is covered too, because the MVP below is minimal either way.

---

## 1. Lean 4 codegen today (evidence)
- Pipeline: elaboration → **LCNF** (base → mono → impure passes, with explicit boxing and refcounting) → **C** via `Lean.Compiler.LCNF.EmitC`. The port to LCNF finished in Lean 4.30 (2026-05-26) ([release notes](https://lean-lang.org/doc/reference/latest/releases/v4.30.0/), [PR #12781](https://github.com/leanprover/lean4/pull/12781), [DeepWiki codegen](https://deepwiki.com/leanprover/lean4/6.3-code-generation)).
- An LLVM emitter (`src/Lean/Compiler/IR/EmitLLVM.lean`) exists, but it is behind `option(LLVM OFF)`, pinned to LLVM 19, and its own header says CI is "dysfunctional" and the code "is not actually tested" ([source](https://github.com/leanprover/lean4/blob/62eed1db4d67327ec8120be05f1a1b0847d74561/src/Lean/Compiler/IR/EmitLLVM.lean), [CMakeLists](https://github.com/leanprover/lean4/blob/master/src/CMakeLists.txt)). **C is the only maintained backend.**
- The generated C targets the `lean.h` ABI (`lean_object*`, RC inc/dec, boxing, closures). The stock runtime (`libleanrt` plus `libleancpp`) pulls in **glibc, GMP, pthreads, libuv and C++ exceptions** (same CMakeLists; also summarized by lean4-baremetal).
- **Freestanding already works.** In [unbalancedparentheses/lean4-baremetal](https://github.com/unbalancedparentheses/lean4-baremetal), about 3,200 lines of C/asm replace the runtime: a slab allocator, refcounting, a minimal libc, a trap on GMP overflow, and no-op thread stubs. It runs `lean -c` output with `-ffreestanding -nostdlib` on bare RISC-V and includes a SHA-256 proven equal to its spec. [dennj/solana-lean](https://github.com/dennj/solana-lean) ships a freestanding runtime whose ABI mirrors `lean.h`, plus adapters for SBF, WASI and bare metal. Missing runtime symbols trap loudly. There is also the [cluck](https://posix4e.github.io/cluck/) Lean unikernel and an [ESP32 port](https://kuruczgy.com/blog/2024/07/31/lean-esp32/).
- **Conclusion:** a "closed world of pure Lean plus syscall stubs" is doable today. Two ways to get there:
  - **(a) Cheap:** keep `EmitC`, swap in a freestanding runtime, and write `_start` plus raw-syscall `@[extern]` stubs.
  - **(b) The "own compiler" from the thesis:** a new emitter from impure LCNF/IR straight to x86-64 asm/ELF. This removes the C compiler from the trusted path. It is weeks of work, not days, and gives up gcc/clang's register allocation and autovectorization.

  Note that (b) still needs a runtime (allocator, RC, closures). That runtime just ends up written in your own asm or C instead of `libleanrt`.

## 2. Solana client surface
Agave has two pipelines ([Anatomy](https://docs.anza.xyz/validator/anatomy), [TVU](https://docs.anza.xyz/validator/tvu), [replay](https://deepwiki.com/anza-xyz/agave/4.1-replay-stage-and-fork-choice)):
- **TPU:** fetch → sigverify → banking → broadcast as shreds.
- **TVU:** Turbine receive/retransmit → blockstore/repair → ReplayStage (SVM execution, bank freeze, fork choice, voting).
- **Gossip** is the control plane.

Rough cost of each client tier:

| Tier | Needs | Size |
|---|---|---|
| **A. Submit-only "lean client"** | Leader schedule (from RPC or gossip), **QUIC + TLS 1.3 to leader TPU**, tx serialization, ed25519 signing | Small. QUIC is the bulk of it |
| B. Shred listener / light follower | Gossip, Turbine shred receive, Reed-Solomon, merkle/sig checks on shreds | Medium |
| C. Replay full node | B + snapshot load, accounts DB, **SVM/sBPF interpreter or JIT**, all builtins/sysvars, bank hash parity | Huge |
| D. Voting validator | C + Tower BFT, banking, PoH, broadcast | Years. See Sig and Mithril |

Facts that shape the MVP:
- **UDP TPU ingestion is gone. QUIC is the only submission path** ([Agave 4.0 notes](https://www.anza.xyz/blog/agave-4.0-patch-notes), [tpu-client-next/quic_networking.rs](https://github.com/anza-xyz/agave/blob/master/tpu-client-next/src/quic_networking.rs)).
- Prior art on full clients: Syndica **Sig** (Zig) is still not a complete validator and needs Agave-supplied leader schedules ([Syndica/sig](https://github.com/Syndica/sig)). Overclock **Mithril** (Go) replays mainnet but isn't production-ready ([mithril](https://github.com/Overclock-Validator/mithril)). Even well-funded teams take years on tier C/D.

**Chosen MVP: Tier A, a submit-and-confirm client.** Lean signs a transfer, a minimal QUIC/TLS stack sends it to the current leader's TPU, and confirmation is read from one RPC `getSignatureStatuses` call over plain HTTP (or over your own socket stub).

## 3. Futex IPC
- **Firedancer model.** Tiles are single-threaded processes, pinned to a CPU and seccomp-sandboxed. They communicate only through hugepage shared-memory links:
  - an **mcache** (a power-of-two ring of fragment metadata with seq numbers)
  - a **dcache** (a payload chunk ring)
  - **fseq/fctl** credit-based backpressure

  Tiles **busy-poll, so there is no futex on the hot path** ([system arch](https://deepwiki.com/firedancer-io/firedancer/1.1-system-architecture), [inter-tile comms](https://deepwiki.com/firedancer-io/firedancer/2.2-inter-tile-communication), [fd_mcache.c](https://docs.rs/crate/firedancer-sys/latest/source/firedancer/src/tango/mcache/fd_mcache.c)).
- **Agave is moving the same way.** The external scheduler uses **shaq** SPSC/MPMC shared-memory queues plus the **rts-alloc** shared slab allocator, with the fds passed over `SCM_RIGHTS` ([agave-scheduler-bindings](https://docs.rs/agave-scheduler-bindings/latest/agave_scheduler_bindings/), [rts-alloc](https://github.com/anza-xyz/rts-alloc)).
- **Where a futex fits.** Use a raw `futex(FUTEX_WAIT/WAKE)` on a 32-bit word in a `memfd`/hugetlb mapping shared across processes. Leave out `FUTEX_PRIVATE_FLAG`, because private futexes are per-process. Each queue is SPSC: a head and a tail on separate cache lines, plus a "waiting" flag. The consumer spins N iterations, then sets `waiting=1`, re-checks, and calls `FUTEX_WAIT` on the tail. The producer calls `FUTEX_WAKE` only if `waiting==1`. That gives Firedancer-style polling under load and zero CPU when idle. It needs about 40 lines of asm/C and no libc: syscall 202 on x86-64.
- **Constraints:**
  - Linux-only. `futex2`/`futex_waitv` needs ≥5.16; the test machine runs 6.12.
  - Lean has no atomics or memory-ordering primitives, so head/tail loads/stores and the futex call must be `@[extern]` stubs. That is the first unavoidable non-Lean code, about 6 functions.
  - Lean's RC objects can't live in shared memory. Queues must carry raw bytes or offsets (`ByteArray` copies, or `USize` offsets into an mmap'd region), the way Firedancer passes chunk indices.

## 4. Crypto and SIMD: where "no dependencies" breaks first
1. **Atomics, futex, mmap, sockets.** These need syscall/asm stubs. They're small, but they are FFI.
2. **ed25519.** Signing one tx is fine in pure Lean on `UInt64` limbs: slow, but correct. *Verifying* at line rate (tier B and up) is not. Firedancer needed hand-written **AVX-512 IFMA** to get ~4.5× over portable ([PR #716](https://github.com/firedancer-io/firedancer/pull/716), [52-bit limb rewrite #9879](https://github.com/firedancer-io/firedancer/pull/9879)). Lean has **no SIMD types or intrinsics**, and a 64×64→128 multiply needs a stub or an emitter intrinsic. Constant-time behaviour is also not guaranteed through Lean's codegen, because of boxing and branches on `Nat`.
3. **SHA-256 (PoH), SHA-512 (ed25519), Reed-Solomon over GF(2^8) for shreds.** These are portable in Lean but want SHA-NI/AVX2/GFNI for any throughput.
4. **QUIC + TLS 1.3** (AEAD AES-GCM or ChaCha20, X25519, HKDF, cert handling). This is the biggest pure-code chunk for tier A. Firedancer proves it can be done with no deps: it wrote `fd_quic` and `fd_tls` from scratch in C.
5. **Bignum.** Avoid `Nat` in hot paths. Without GMP the freestanding runtimes trap on overflow, which is good, and it forces fixed-width code.

A custom emitter (path b) is what would let you emit SIMD/`mulx` for marked functions. That is the strongest *technical* argument for writing your own backend instead of reusing `EmitC`.

*Resolved Nov 27, 2026: path b is what happened. SIMD became compiler intrinsics in `lsc` (VEX/EVEX encoders in `Lsc/X64.lean`), selected at runtime by CPUID dispatch (`Cpu` in `rt/Intrinsics.lean`, XCR0-gated) — no stubs, no FFI. SHA-256 gained a SHA-NI path (≈590–620 MB/s on the live demo host vs ≈103–115 scalar, ≈5.4×; openssl still ≈3.2× ahead), ed25519's field multiply an AVX-512-IFMA path (limb-exact against the scalar multiply; single-op verify at parity-to-behind — batched verification is the follow-up that should make it pay), and AES-128-GCM a VAES wide-CTR path (≈+16%, GHASH still 128-bit serial). SHA-512 stays scalar: Zen 5 exposes no SHA-512 extension. Numbers and raw transcripts: PHASE1.md's SIMD section and `evidence/simd/`.*

## Architecture sketch (MVP = tier A)

```
Lean src ──lean (frontend)──▶ impure LCNF / IR
            │
            ├─ path a (week 1):  EmitC ──▶ gcc -ffreestanding -nostdlib -static
            └─ path b (later):   own emitter ──▶ x86-64 asm ──▶ as/ld (or own ELF writer)
                                   + intrinsics: atomics, futex, mulx, AVX2
linked with: freestanding lean.h runtime (slab alloc, RC, closures) + _start + syscall stubs
            ▼
static ELF, zero DT_NEEDED

Processes (each a static ELF, shared memfd/hugetlb workspace, SPSC rings + futex doorbells):

[sign]  build+sign tx ──ring──▶ [net] QUIC/TLS → leader TPU (UDP sock)
   ▲                                │
   └──────ring (status)──── [rpc] HTTP getSignatureStatuses / getLeaderSchedule
```

## Easy vs hard
**Easy (days):**
- Freestanding static Lean ELF (existing runtimes to copy)
- Raw-syscall stubs
- Futex SPSC ring across processes
- Tx wire format and ed25519 *sign*
- Talking to RPC over plain HTTP

**Hard (the real work):**
- QUIC + TLS 1.3 in pure Lean
- Fast, constant-time ed25519/SHA without SIMD in Lean
- A real own backend (register allocation, calling convention matching `lean.h`, tail calls, RC/reuse semantics)
- Anything past tier A: shreds, the SVM, the accounts DB, consensus parity with Agave and Firedancer

## Next experiment (≤1–2 days)
**Spike: "zero-dependency Lean ping-pong over a futex ring."**
1. Install elan and Lean 4.30+. Write `Ring.lean` with `@[extern]` decls: `shm_open_memfd`, `mmap`, `load_acquire_u32`, `store_release_u32`, `futex_wait`, `futex_wake`, `write`, `exit`.
2. Write `stubs.S`/`stubs.c` with raw `syscall` instructions only and no libc.
3. Vendor a freestanding runtime: start from lean4-baremetal `runtime/` and retarget its platform layer to Linux syscalls instead of UART.
4. Build two static ELFs (producer and consumer) with `lean -c` and `gcc -ffreestanding -nostdlib -static`. Check `readelf -d` shows no NEEDED entries.
5. Measure round-trip latency over 1M messages, spin-only vs spin-then-futex, and idle CPU.
6. Stretch goal: the producer computes SHA-512 in pure Lean over each message, which gives a first Lean-vs-C crypto throughput number.

**Success:** a static, libc-free Lean IPC pair with measured latency, plus a list of exactly which runtime symbols had to be stubbed. That list becomes the spec for the custom emitter in path b.

## Open questions at the time
*Since resolved: tier A first, own emitter first (no `EmitC`/gcc in the product), and no asm/C layer: syscalls, atomics and SIMD are compiler intrinsics.*

1. **Scope:** a submit-only client (tier A), or do you want to follow or replay chain state (B/C)? This changes the effort by about 100×.
2. **Is "no dependencies" about the C compiler too?** Should `EmitC` plus gcc `-nostdlib` be allowed for v0, with the own Lean→x86 emitter as phase 2? Or must the emitter come first?
3. **Where may non-Lean code live?** Is a small asm stub layer (syscalls, atomics, maybe SIMD crypto kernels) acceptable, or should those become compiler intrinsics in the custom backend?
