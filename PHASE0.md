# Phase 0: Lean → own x86-64 backend → static ELF, plus a futex SPSC ring

*Run Thu Nov 26, 2026, about 12:05–12:30 PM ET, on the shared box: 8 vCPU Intel Xeon VM, 1 thread per core, Linux 6.12.113. Local git only (commit `e7bc28d`). No GitHub repo, no network client, no mainnet, no secrets.*

## Result
**Phase 0 is done.** A Lean program goes through the stock Lean 4.36.0 frontend to `Lean.IR` decls. **`lsc`** is a new backend written in Lean, about 520 lines. It turns those decls into x86-64 machine code and writes a static ELF. No C backend, no gcc/clang/as/ld and no libc are anywhere in the output path. The spike is two processes created with `clone` that share an mmap with two SPSC rings, using atomics and `mfence` plus futex wait/wake. It runs 1,000,000 ping-pongs with **0 bad replies** in every mode.

## What was built
| Path | What | Lines |
|---|---|---|
| `Lsc/Dump.lean` | Runs `Lean.Elab.runFrontend` in-process and pulls this module's `Lean.IR.Decl`s (`IR.getDecls env`) | 15 |
| `Lsc/X64.lean` | x86-64 encoder in Lean: REX/ModRM/SIB, mov/ALU/shift/div/setcc/jcc/call, `syscall`, `lock xadd`, `lock cmpxchg`, `xchg`, `mfence`/`lfence`, `pause`, `rdtsc`, rel32 label fixups | 148 |
| `Lsc/Codegen.lean` | IR → machine code: whole-program from `LscRt.start`, worklist of reachable decls, builtins, intrinsics, ctors/projections, join points, case, self-tail-call → jump | 310 |
| `Lsc/Elf.lean` | ELF64 writer: `ET_EXEC`, one `PT_LOAD`, no interpreter, no dynamic section, no section headers | 25 |
| `rt/Intrinsics.lean` | `@[extern] opaque LSC.*` declarations the backend lowers straight to instructions | 35 |
| `rt/Runtime.lean` | Runtime **in Lean**: `_start` → `LscRt.start` mmaps a 16 GiB `MAP_NORESERVE` arena, then bump `alloc`, `lsc_main`, `exit_group` | 18 |
| `prog/t1.lean` | Trivial program: recursion, a structure (heap ctor plus sproj), a string literal printed via `write`; exit code 42 | 10 |
| `prog/pingpong.lean` | The spike: rings, futex, fork, pinning, TSC histogram, decimal printing, all in Lean | 201 |
| `evidence/` | strace output, run logs, throwaway C baseline | |

**Pipeline:** `lsc build out.elf prog.lean` concatenates `rt/Intrinsics.lean + prog + rt/Runtime.lean` and runs the Lean frontend and the standard LCNF → IR passes. lsc codegen then emits x86-64 bytes and the ELF bytes are written with `IO.FS.writeBinFile`.

**Bootstrap note:** the `lsc` tool itself is an ordinary Lean executable built by `lake`, which compiles Lean via its bundled C toolchain. That touches only the compiler tool, never the produced binaries. Self-hosting lsc would remove it, but that needs closures, `Nat`/bignum, `String`/`Array` with RC and more, so it belongs to a later phase.

**Intrinsics** (lowered inline, nothing hand-written in `.s` or `.c`):
- `syscall6`
- `load8/16/32/64`, `store8/16/32/64`
- `xadd64` (lock xadd), `cas64` (lock cmpxchg), `xchg64`
- `mfence`, `pause`, `rdtsc` (lfence; rdtsc)
- `futexWait`/`futexWake` (syscall 202, shared, not `FUTEX_PRIVATE`)
- `after` (sequencing), `globals` (64 KiB static area), `writeStr`

## Verification
- **Static, no libc:** `file` reports "ELF 64-bit LSB executable, x86-64, statically linked, no section header". `ldd` reports "not a dynamic executable". `readelf -d` shows no dynamic section. `nm` shows no symbols. There is a single `PT_LOAD` at 0x400000 with entry 0x400078.
- **Sizes:** `t1` is 67,320 B and `pingpong` is 79,800 B. Of that, 64 KiB is the zeroed globals area, so pingpong is about 14 KB of code and data.
- **strace of `t1`** (`evidence/strace_t1.txt`): execve, `mmap` (arena), `write`, `exit_group(42)`. That is the entire trace.
- **strace -f of a 2,000-message run** (`evidence/strace_summary.txt`, full log in `strace_small.txt.gz`): only raw syscalls the program issued itself:
  - futex 36,322 calls, of which 6,820 returned EAGAIN (the expected lost-race path)
  - write 97, mmap 13, clock_gettime 12, sched_setaffinity 12
  - clone 6, wait4 6, exit_group, execve

  There is no `brk`, no `arch_prctl`/TLS setup and no loader activity.

## Measured numbers (`./out/pingpong`)
**Setup:** parent pinned to CPU 2, child to CPU 4. Ping-pong uses N = 1,000,000 round trips after a 20k warm-up. RTT is measured per round trip with `lfence; rdtsc` and converted to ns against `CLOCK_MONOTONIC` over the run. Histogram buckets are 1 TSC tick wide and cap at about 437 µs, so a max reading of 436,9xx ns means "≥ cap". There were 3 runs: one in the first build session, plus the 2 in `evidence/runs.txt`.

| Mode | RTT p50 | p99 | p99.9 | Round trips/s |
|---|---|---|---|---|
| busy-poll | 678–681 ns | 802–938 ns | 1.3–5.4 µs | 1.38–1.41 M |
| futex wait (spin=0) | 7.44–7.75 µs | 10.2–12.2 µs | 28.8–31.4 µs | 118–126 k |
| hybrid (spin 4096, then futex) | 643–715 ns | 751–834 ns | 1.28–1.57 µs | 1.34–1.47 M |

Streaming one way, 10M messages, producer spins when the ring (1024 slots) is full, checksum verified:

| Mode | msgs/s | ns/msg |
|---|---|---|
| busy-poll | 10.4–11.9 M | 84–97 |
| futex (spin=0) | 1.68–1.80 M | 555–597 |
| hybrid (spin=4k) | 5.27–5.70 M | 176–190 |

**Throwaway gcc -O2 C baseline** of the same busy algorithm (`evidence/c-baseline-throwaway/`; comparison only, never product), 2 runs: ping-pong p50 500–501 ns, p99 663–743 ns, 1.84–1.89 M round trips/s; stream 92–137 M msgs/s (7.3–10.9 ns/msg).

What the numbers say:
- **Ping-pong** is dominated by the cross-core cache-line handoff. Our naive code is only about 1.35× off C.
- **Streaming** exposes the codegen: about 10× slower. Every IR variable lives in a stack slot, every helper is a real call, and nothing is register-allocated or inlined.
- **Futex wake-to-run** costs about 7 µs per round trip on this VM. Hybrid spin-then-sleep keeps busy-poll latency and still sleeps when idle. That is the right default for "tiles" that are not on dedicated cores.

## Ring design (as built)
- Each ring has `head` @0, `tail` @128, `waiting` @256 (each on its own 128-byte line) and 1024 u64 slots @512.
- **Producer:** wait for space; store the slot; store head (TSO makes a plain store a release); then in futex mode, `mfence`, read `waiting`, and `futexWake(head)` only if it is set.
- **Consumer:** read tail/head; if empty, spin `spin` times with `pause`, then set `waiting=1`, `mfence`, re-check head, and `futexWait(head, low32(tail))`.
- Together this is a Dekker handshake with both sides fenced, so a wakeup can't be lost. The `wait4` and checksum results confirm it, with 0 mismatches over 6 × 10M + 3 × 1M messages per run.

## Unsupported Lean features (today)
- **Closures:** `pap`/`ap`, and therefore higher-order functions that survive specialization. The spike had to use a `kind` selector instead of a lambda.
- **`Nat`/`Int` arithmetic:** only small literals as tagged values; no bignum and no `Nat.*` builtins.
- **String operations:** only literals (laid out as `lean_string_object`) plus `writeStr`. `Array`, `ByteArray`, `Float`, `Thunk`, `Task` and `IO`/`EIO`/`ST` are not supported either. Effects go through explicit `UInt64` token threading instead of the IO monad.
- **No reference counting or GC:** `inc`/`dec`/`del` are no-ops; memory comes from a 16 GiB NORESERVE arena and is never freed. `reset`/`reuse` always allocate fresh, which is correct but wasteful, and `isShared` always returns 1.
- **Boxing:** `u64`/`usize` boxes are heap-allocated (16 B), smaller scalars are tagged, and `struct`/`union` IR types are rejected.
- **Imports:** only `Init` is available, and only the builtins lsc lowers: `UInt8/16/32/64/USize` add/sub/mul/div/mod/and/or/xor/shl/shr/complement/neg/decEq/decLt/decLe/toUIntN. Any other library call fails to compile with a named error. `import`/multi-module is not supported; sources are concatenated.
- **Tail calls:** only self tail calls become jumps. Mutual recursion grows the stack.
- **Code quality:** no register allocation or inlining.
- **Image layout:** a single RWX segment; it should be split into W^X.
- **Optimizer hazard:** Lean treats `opaque` externs as pure. It may common up (CSE) identical calls, drop unused results (DCE) or hoist calls with constant arguments into closed terms. lsc recomputes closed terms at every use, which preserves effects but costs speed. **Fix next:** `@[never_extract]` on the intrinsics, a backend check that every intrinsic result is consumed, and longer term a proper IR world-token type.

## Next steps toward the full node
- **P0.5 compiler (before any crypto):**
  - linear-scan register allocation and inlining (target: stream within 2× of C)
  - closures
  - `Array`/`ByteArray` with real RC (or region/arena per tile)
  - small-`Nat` fast path plus a Lean bignum
  - `never_extract`; W^X segments; multi-module (load `.olean` IR or IR-serialize per module)
  - a differential test harness against the stock Lean compiler, as a throwaway oracle
- **P1 crypto with SIMD intrinsics:**
  - vector types as opaque Lean structures lowered to ymm/zmm, plus `mulx`/`adcx`/`adox`, SHA-NI, AES-NI/VAES, PCLMUL, GFNI intrinsics
  - SHA-256 (PoH) and SHA-512, ed25519 sign/verify (field arithmetic in 51- or 52-bit limbs)
  - RFC 8032 and Wycheproof vectors, a constant-time review of the emitted code, and benchmarks against Firedancer's `fd_ed25519`
- **P2 QUIC + TLS 1.3:**
  - UDP via `sendmmsg`/`recvmmsg`, X25519, AES-GCM/ChaCha20, HKDF, certificates
  - test against a **local** `solana-test-validator` TPU and Agave `tpu-client-next` only
- **P3 gossip, Turbine/shreds, repair:**
  - bincode, CRDS, ping/pong, Reed-Solomon GF(2^8) via GFNI/PSHUFB
  - a tile topology on these futex rings: net → verify → shred → store
- **P4 replay plus accounts DB:**
  - snapshot load, accounts DB, sBPF interpreter, then a JIT reusing the lsc x86 encoder
  - builtins/sysvars
  - bank-hash parity against Agave on devnet/testnet ledgers
- **P5 voting:** Tower BFT, PoH, leader pipeline (pack/bank), broadcast, plus a long soak test in non-voting mode before any vote.

## Reproduce
`scripts/phase0.sh`, or:
```
export PATH=$HOME/.elan/bin:$PATH && lake build
./.lake/build/bin/lsc dump rt/Intrinsics.lean prog/t1.lean rt/Runtime.lean   # show Lean IR
./.lake/build/bin/lsc build out/pingpong prog/pingpong.lean && ./out/pingpong
```
`out/` is rebuildable output.
