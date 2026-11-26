# Phase 0.5: compiler hardening

*Run Thu Nov 26, 2026, about 12:28–1:00 PM ET, on the shared box (8 vCPU Xeon VM, Linux 6.12). The box was heavily loaded by other work during the benchmarks: load average between 12 and 93 on 8 CPUs. Treat every number as a range, not a precise figure.*

## Status by step
| # | Step | Status | Commit |
|---|---|---|---|
| 1 | Effect safety: `@[never_extract]`, token-chain checker, regression tests | **done** | `2f2157f` |
| 2 | Linear-scan register allocation, with `--no-ra` stack mode kept | **done** | `2e03e20` |
| 3 | Inlining of small functions | **done** (also has a `--no-inline` switch) | `d2d7444` |
| 4 | Closures (`pap`/`ap`, closure objects) | **not started**: still a compile error "closures unsupported" | — |
| 5 | `Array`/`ByteArray` | **not started** | — |
| 6 | Split ELF: R+X text and R+W data, no RWX | **done** | `065bbe9` |
| 7 | Benchmark re-run against Phase 0 and gcc -O2 | **done** (below) | this commit |


**Stopped at:** steps 4 and 5. Closures need a closure object layout, plus a generic apply routine that handles under- and over-application, emitted by the backend. Arrays need either reference counting or a region policy so copy-on-write `set!` stays correct. Both are the next run.

## 1. Effect safety
- **`@[never_extract]`** is now on all 18 effectful intrinsics. In Lean 4.36 this blocks closed-term extraction (`LCNF/ExtractClosed.lean`) and CSE (`LCNF/CSE.lean`). `after` and `globals` stay pure.
- **Token-chain checker** (`Lsc/Effects.lean`). The rule: every effect must consume the latest effect's result, and every return must depend on the last effect on that path. Control dependency through `case` counts. Join points are tracked. A call to a *pure* user function cuts the dependency, because Lean may inline it and drop an ignored token. The check runs twice:
  - on the **initial LCNF** (`LCNF.toDecl`, before any optimization), which catches source mistakes;
  - on the **final IR** that lsc compiles, which catches anything the optimizer did.

  Any violation fails `lsc build` with exit code 2.
- **Tests** (`tests/run_effects.sh`, 6/6 PASS):
  - `ok_two_writes`: two *identical* `writeStr 1 "tick\n"` calls, then `A`, then `B`. stdout is exactly `tick tick A B`, and strace shows two `write(1, "tick\n", 5)` syscalls in order.
  - Rejected at build time:
    - `bad_unused`: `let _ := writeStr ..`
    - `bad_fork`: two effects on the same token
    - `bad_stale_branch`: the else branch returns the old token
    - `bad_pure_cut`: the token is routed through a pure function that ignores it
  - **The hazard is real.** `lsc build-unchecked` of `bad_unused` produces a binary that prints only `kept`: Lean's dead-code elimination silently removed the discarded write.

## 2. Register allocation
- `Lsc/RegAlloc.lean` is a linear scan over IR positions, numbered in exactly the order codegen emits.
- **Why intervals are sound:** every jump in lsc's layout is forward except the self-tail-call back-edge. Parameters stay live across the whole function when that back-edge exists.
- **Registers:** 10 allocatable (rbx, r12–r15, rsi, rdi, r8–r10), callee-saved in lsc's private ABI. rax, rcx, rdx and r11 are scratch. Spill heuristic: the interval that ends furthest away.
- **Syscall sites** save and restore rdi, rsi, r8, r9 and r10 around the instruction.
- **Bug found and fixed:** a syscall clobbered the caller's live registers. It crashed `pingpong` and was traced with gdb plus the new `out/*.map` symbol map.
- `lsc build --no-ra` keeps the Phase 0 stack-only code generation.

## 3. Inlining
- `Lsc/Inline.lean` handles IR-level non-recursive callees of up to 24 nodes, for 2 rounds.
- `let x := g ys; b` becomes `block jk(x) := b; block je(params) := body_g[ret ↦ jmp jk]; jmp je ys`. Join points bind the parameters, so no copy instruction is needed, and every jump stays forward.
- Hot effect: `PP.push` is inlined into `pingLoop`, `feed` and `echo`.

## 6. Split ELF (W^X)
- **Segment 1 (R+X):** headers, code and string literals.
- **Segment 2 (R+W):** a 64 KiB bss (globals), page-aligned, with filesz 0.
- `readelf -l`: two `LOAD` segments, flags `R E` and `RW`.
- At runtime, `/proc/<pid>/maps` of `pingpong` shows `r-xp` text and `rw-p` bss, with **0 `rwx` mappings** (`evidence/maps_pingpong.txt`).
- Binaries also got smaller, because the globals are now bss: `t1` went from 67,320 B to 4,096 B and `pingpong` from 79,800 B to 24,576 B.

## 7. Benchmarks
**Same harness as Phase 0:** parent on CPU 2, child on CPU 4. Ping-pong is 1M round trips after a 20k warm-up; streaming is 10M messages. Ranges are min–max over 2 interleaved runs per build (`evidence/p05_runs.txt`). Phase 0 numbers come from `PHASE0.md`, measured on a quieter box.

| Metric | Phase 0 (stack) | P0.5 `--no-ra` (stack) | P0.5 RA | P0.5 RA + inline | gcc -O2 C (throwaway) |
|---|---|---|---|---|---|
| Ping-pong busy p50 | 678–681 ns | 613–622 ns | 552–594 ns | **552–553 ns** | 425–482 ns |
| Ping-pong busy p99 | 802–938 ns | 743–782 ns | 656–722 ns | **641–658 ns** | 532–622 ns |
| Ping-pong busy round trips/s | 1.38–1.41 M | 1.53–1.54 M | 1.57–1.69 M | **1.69–1.71 M** | 1.93–2.16 M |
| Ping-pong futex p50 | 7.44–7.75 µs | 7.45–7.47 µs | 7.16–7.32 µs | 7.06–7.90 µs | — |
| Ping-pong futex round trips/s | 118–126 k | 111–118 k | 105–131 k | 130 k (run 2)† | — |
| Ping-pong hybrid p50 | 643–715 ns | 648–702 ns | 516–547 ns | 544–549 ns | — |
| Stream busy msgs/s | 10.4–11.9 M | 12.5–13.0 M | 11.0–12.2 M | 12.7–13.3 M | 111–153 M |
| Stream busy ns/msg | 84–97 | 77–80 | 82–91 | 75–78 | 6.6–9.0 |
| Stream futex msgs/s | 1.68–1.80 M | 1.74–1.91 M | 2.05–2.26 M | 1.74–1.98 M | — |
| Stream hybrid msgs/s | 5.27–5.70 M | 5.50–5.61 M | 6.22–6.31 M | 6.18–6.22 M | — |

† In run 1 of RA + inline, the futex and hybrid ping-pong measurements hit a load spike: the 1-minute load average reached 93 while it ran. They dropped to 40k and 45k round trips/s with p99 around 308 µs, so they are excluded. Run 2 on the same binary gave 130k and 1.73M. A single quieter run just after the inlining commit gave busy p50 520 ns at 1.79M round trips/s.

**What changed:**
- **Ping-pong:** busy-poll p50 improved by 125 ns (678 → 552 ns, about 18%) and round trips by about 21%. The gap to C shrank from about 1.36× to about 1.15–1.3×.
- **Streaming:** not fixed. It is still about 8–11× slower than C, and RA and inlining barely moved it (77–91 ns/msg across all lsc builds). Codegen overhead alone doesn't explain that. My working hypothesis: per-message call/return overhead in the non-inlinable recursive `pop`/`waitSpace` loops, plus our producer waiting on each tail load where C's out-of-order execution overlaps them. **Next:** run `perf stat`/`perf record` on the stream test, lower self-recursive loops into in-function loops, and cache `head` and `tail` locally the way Firedancer's fseq/credits do.
- **Correctness:** all 9 benchmark runs had `bad=0` and every stream checksum was `ok`.

## Still unsupported after P0.5
- Closures and arrays (steps 4 and 5 above).
- `Nat` bignum, reference counting/GC, `Float`, `struct`/`union` IR types.
- Only self tail calls become jumps; mutual recursion grows the stack.
- No multi-module imports; sources are concatenated.
- Recursive functions are never inlined.

## Next
1. Closures, with a backend-emitted apply routine for under- and over-application.
2. `Array`/`ByteArray`/`UInt64` arrays with RC (or a region policy) and copy-on-write semantics, then the P1 crypto (SHA-256, SHA-512, ed25519) with SIMD intrinsics.
3. The streaming-throughput investigation (perf).
4. Lowering self-recursive loops.
5. A peephole pass to remove redundant `mov`s.

## Reproduce
```
export PATH=$HOME/.elan/bin:$PATH && lake build
./tests/run_effects.sh
./.lake/build/bin/lsc build [--no-ra|--no-inline] out/pingpong prog/pingpong.lean && ./out/pingpong
```
