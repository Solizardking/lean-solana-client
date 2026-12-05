# Bug Ledger — every distinct bug mined from git history + phase docs

Mined 2026-11-29 from `git log --all` (full commit messages and diffs) and
PHASE0.md, PHASE05.md, PHASE1.md, PHASE2.md, PHASE3-GOSSIP.md,
PHASE5-SLICE2.md, PHASE5-VOTING.md, README.md (searched for
fix/bug/wrong/hazard/regression/clamp/overflow). Every entry cites a real
commit sha or a real doc passage. No invented bugs.

**Re-run the new suite:** `bash tests/props/run_props.sh`
**Final recorded run (2026-11-29, this VM): exit status 0 — all PASS**
(full output reproduced at the bottom of this file).

Status key: **NEW** = new test in `tests/props/` · **ALREADY-COVERED** =
an existing test in `tests/` already catches it (path given) ·
**NEW+COVERED** = existing coverage existed but only in a weaker form, and
the new property strengthens it · **UNTESTABLE** = no test written, reason
in the last section.

| Bug | Source | Bug (one line) | Covering test | Status |
|---|---|---|---|---|
| BUG-01 | `3228e73` "RA fix: folded base stays live at tail stores" (diff: `Lsc/RegAlloc.lean` walk of a non-tail `.fap` didn't call `exprUses` on its args) | Register allocator dropped a base pointer's liveness at a non-tail call, so folded `[base+K]` loads/stores after the call could use a reused register | `tests/props/compiler_props.lean` property B: 4096 folded `[buf+8i]` stores interleaved with non-tail calls whose args are folded loads, all slots re-derived from a PRNG and compared (RA default + `--no-ra` control) | **NEW — PASS** (bad=0, both modes) |
| BUG-02 | `59539e6` "jmp token fix in checker" (diff: `Lsc/Effects.lean` `dA != st.last` → `tokOk st dA` at join-point jumps, LCNF + IR) | Effect checker used strict token equality at join-point jumps, falsely rejecting programs whose effect token legitimately arrives via the join point's context | `tests/props/effects_jmp_ok.lean` (positive: accepted, stdout exactly `A,B,C,C`) + `tests/props/effects_jmp_bad.lean` (negative: stale token returned as result must still be rejected) in `run_props.sh` | **NEW — PASS** (both directions) |
| BUG-03 | `7623448` "STREAM/CRYPTO length past packet end" (diff: `frames` gained `if q > endp \|\| n > endp - q then after n 3`) | STREAM frame with declared length past the packet end was handed to `onStream`, reading/writing past the packet | `tests/props/quic_props.lean` frames test: truncated STREAM frame returns 3 and the SRX region is byte-for-byte unchanged; a well-formed frame is still accepted | **NEW+COVERED — PASS** (existing `tests/quic/fuzz_frames.lean` via `tests/run_quic_interop.sh` only asserts no crash/hang; the new test asserts no writes + exact return code) |
| BUG-04 | `7623448` (same `frames` diff, CRYPTO branch) | CRYPTO frame with declared length past the packet end was handed to `onCrypto` | Same frames test, CRYPTO variant: returns 3, CRX region unchanged | **NEW+COVERED — PASS** (same fuzz caveat as BUG-03) |
| BUG-05 | `7623448` (diff: `onCrypto` guard `off + n > 0x10000` → `off > 0x10000 \|\| n > 0x10000 \|\| off + n > 0x10000`) | `off + n` wraps modulo 2^64 (e.g. off ≈ 2^64−10, n = 20), so the old single-sum check passed and the copy wrote at a wrapped address | `tests/props/quic_props.lean` onCrypto reject sweep: 8 oversize/wrap (off, n) pairs, CRX+HAVE sentinel regions and F_CONTIG verified untouched | **NEW — PASS** (bad=0) |
| BUG-06 | `7623448` (diff: same guard change in `onStream`, limit 0x100000) | Same wrap bug in the stream reassembly buffer | `tests/props/quic_props.lean` onStream reject sweep: 8 oversize/wrap pairs, SRX+SRXH sentinels, F_SRXCONTIG and F_SRXFIN verified untouched | **NEW — PASS** (bad=0) |
| BUG-07 | `7623448` (diff: `ackSpan` clamped to `ld c (F_PN + 16)`, "a hostile peer cannot force work") | A hostile ACK span `[lo, hi]` with hi ≫ packets sent made the client iterate/ack packet numbers never sent | `tests/props/quic_props.lean` ackSpan test: np = 10, span `[0, 1000000]` acks exactly pn 0–9 (ACKED_BYTES = 1000, INFLIGHT = 0); a planted never-sent entry at pn 500 stays state=1 | **NEW — PASS** (bad=0) |
| BUG-08 | `7623448` (diff: `let cnt := if cnt > 256 then 256 else cnt` in `onAck`) | ACK range count from the wire was unbounded; `ackRangesRx` would parse as many ranges as the peer claimed | `tests/props/quic_props.lean` ACK-cap test: ACK with cnt = 5000 must advance the cursor past exactly 256 ranges (buf+5+512); cnt = 2 sanity case exact | **NEW+COVERED — PASS** (fuzz covered only no-hang) |
| BUG-09 | `7623448` (diff: RTT branch gained `largest < np` using `F_PN + 16`) | RTT sample / PTO state was updated from an ACK whose largest pn was never sent | `tests/props/quic_props.lean` PTO test, hostile half: largest = 50 ≥ np = 10 leaves F_PTO at its sentinel and F_LACKED at 0 | **NEW — PASS** (part of the fc3f20a/7623448 PTO property, bad=0) |
| BUG-10 | `0d5f9c0` "ed25519 verifyStrict … test shows plain cofactorless verify accepts the identity forgery" (also PHASE2.md §6) | Plain cofactorless RFC 8032 verify accepts the identity forgery A = R = identity point, S = 0, for any message | Existing: `tests/crypto/ed_strict.lean` via `tests/run_ed25519.sh` (26/26). New property: `tests/props/ed_strict_props.lean` — full 8×8 small-order A×R cross product with S = 0 (64/64 strict-rejected, self-contained, no nacl fixture), the forgery itself (plain = 1, strict = 0), and 32 in-Lean honest signatures (strict + plain accept) | **NEW+COVERED — PASS** (all three lines, total_bad=0) |
| BUG-11 | `fc3f20a` "PTO rearm on ACK" (diff: `st c F_PTO (tn + 2 * ns + 20000000)` added in `onAck`) | On a newly-largest ACK the probe-timeout deadline was never rearmed, leaving a stale PTO | `tests/props/quic_props.lean` PTO test: F_PTO sentinel 111 must move to a value > now and F_LACKED must advance to largest+1 after a valid 1-RTT ACK | **NEW — PASS** (bad=0) |
| BUG-12 | `2f2157f` + PHASE05.md §1 + PHASE0.md "Optimizer hazard" (same hazard, two doc sources — counted once) | Lean's CSE/DCE could drop, duplicate or reorder effectful intrinsics whose token result was unused, forked, cut by a pure function, or stale on a branch (`@[never_extract]` + token-chain checker fix) | Existing: `tests/effects/bad_unused.lean`, `bad_fork.lean`, `bad_stale_branch.lean`, `bad_pure_cut.lean` (all must be rejected) and `ok_two_writes.lean` via `tests/run_effects.sh` — including the documented proof that an unchecked build of `bad_unused` prints only `kept` | **ALREADY-COVERED** (no new test; the existing set is exactly the regression set shipped with the fix) |
| BUG-13 | `d2d7444` "syscall sites save/restore clobbered allocatable regs" + PHASE05.md §2 "Bug found and fixed: a syscall clobbered the caller's live registers. It crashed pingpong" (same bug, two sources — counted once) | A syscall clobbered caller-live allocatable registers at the syscall site | `tests/props/compiler_props.lean` property A: 10 live values carried across 500 getpid syscalls must match a pure no-syscall reference checksum (RA default + `--no-ra` control) | **NEW — PASS** (both modes) |
| BUG-14 | `065bbe9` "split ELF — R+X text, R+W bss globals, no RWX" (pre-fix state documented in PHASE0.md: one `PT_LOAD`, RWX) | Produced binaries had a single RWX load segment (W^X violation) | `run_props.sh` split-ELF check: `readelf -lW` on a built props binary must show no RWE LOAD segment (observed: 2 LOAD segments, none RWE) | **NEW — PASS** |
| BUG-15 | PHASE3-GOSSIP.md: "A PullRequest bloom with zero keys would vacuously 'contain' every hash … The client sends 8 random keys and a zeroed 1408-bit vector … mask = !0 / mask_bits = 0" | Zero-key bloom filter vacuously matches everything on the receiver side / elicits nothing as a sender | Existing: `tests/gossip/vectors.lean` T4 `pull-layout` via `tests/run_gossip.sh` — asserts bloom key count = 8 at the exact wire offset, bits len = 22 words, num_bits_set = 0, mask = 0xFFFFFFFFFFFFFFFF, mask_bits = 0 | **ALREADY-COVERED** |
| BUG-16 | PHASE3-GOSSIP.md: "Pong hash is not plain SHA-256(token): it is SHA-256(`"SOLANA_PING_PONG"` ‖ token) … the Agave `ping_pong.rs` prefix is authoritative" | Implementing the brief's plain SHA-256(token) would produce Pongs no Agave node accepts | Existing: `tests/gossip/vectors.lean` T6 `pong-hash` via `tests/run_gossip.sh` — SHA-256(prefix ‖ 0³²) checked against an independent hashlib digest | **ALREADY-COVERED** |
| BUG-17 | PHASE3-GOSSIP.md: "ContactInfo is *not* plain fixint bincode" (short_vec / `serde_varint` LEB128 fields) + PHASE3 table row on the same trap | Encoding ContactInfo as plain fixed-int bincode produces bytes Agave cannot parse | Existing: `tests/gossip/vectors.lean` T1 `ci-bytes` (encoder output == hand-computed 77 B), T2 `ci-decode`, T4 `pull-layout` (exact 421 B and spot offsets) via `tests/run_gossip.sh` | **ALREADY-COVERED** |
| BUG-18 | PHASE1.md SIMD section: "legacy SHA-NI forms need a REX prefix to address xmm8–15 (`shaRex`)" (implementation in `Lsc/X64.lean` `shaRex`, landed with the SHA-NI path `5359fec`) | SHA-NI instructions encoding xmm8–15 without a REX prefix silently address the wrong registers, corrupting SHA-256 on the SHA-NI path | Existing: `tests/run_sha.sh` forced-path vectors — `sha256n` (SHA-NI) lines must equal the FIPS digests and the scalar `sha256s` lines, incl. the 1M-'a' case | **ALREADY-COVERED** |

## Fixed bugs that could NOT be turned into a test here

| Bug | Source | Concrete reason |
|---|---|---|
| ReadAll ambiguity | `ffe4f1a` "Fix readAll ambiguity: bench_ed and ed_vectors use CU.readAll" | Not a runtime bug: a Lean name-resolution ambiguity at compile time. There is no runtime property to assert — the regression check *is* that `tests/crypto/ed_vectors.lean` and `prog/crypto/bench_ed.lean` compile, which every run of `tests/run_ed25519.sh` already performs. |
| RTT histogram clipping at 65535 ticks | `af93cb8` "widen RTT histogram to 262,143 TSC ticks … percentiles beyond range shown as '>=' instead of a clipped value (futex RTTs … exceeded the old 65,535-tick cap)" | The fix spans three non-library surfaces: the `FB` constant in the demo program `demo/prog/live_ring.lean`, the C baseline `demo/c/ring_live.c`, and percentile *rendering* in `demo/server.py` / `demo/web/index.html`. No histogram or percentile function is exposed to an lsc test program, and the observable failure (a percentile printed as a clipped number instead of `>=`) only exists in the demo web page. A Lean test would have to re-implement the percentile logic, which would test the copy, not the shipped code. |
| 1-RTT key update missing (quinn interop failure) | `fc3f20a` "1-RTT key update (RFC 9001 §6, needed for quinn)" | The failure only manifests against a live QUIC peer that initiates a key update (quinn-perf upload). It is inherently a network interop test, and this task's constraints (and this sandbox, which blocks unconnected UDP sendto) allow pure computation only. It is already covered conditionally by `tests/run_quic_interop.sh`, which runs the quinn-perf 20 MB upload case when `QUINN_PERF` is built and prints SKIP otherwise. |
| Swapped vote-fixture timestamp labels | `40b5219` "demo: fix swapped vote-fixture timestamp labels" (the 78-byte VoteStateUpdate vector has no timestamp; the 66-byte one has Some(1700000000)) | The bug was two reversed text labels in static demo HTML (`demo/web/index.html`). No code path computes them, so no lsc or shell test can catch a recurrence; the underlying encoder facts are themselves covered by `tests/run_vote.sh` (6/6 byte-exact vectors). |
| Ring table overflowing its card | `cf1f726` "Live demo: ring table no longer overflows its card" | A one-line CSS/layout fix in `demo/web/index.html`. Visual only; no executable behaviour to assert. |

## Considered and excluded (not bugs)

- PHASE5-VOTING.md's corrections of the original design brief (e.g. the
  4-account list belonging to legacy `vote()`/`vote_switch()`, not
  UpdateVoteState) and PHASE5-SLICE2.md's stake-minimum note: the shipped
  code (`9668dd2`, `4793b1d`) implemented the correct form first; no
  buggy version was ever committed, so there is no regression to test.
  The encoders are covered by `tests/run_vote.sh` / `run_tower.sh` /
  `run_init.sh` / `run_switch.sh`.
- The Phase 0.5 streaming items in PHASE05.md §1b (cached head/tail
  indices, imm operands, loop-aware spills, parallel-move tail calls in
  `59539e6`) are performance fixes with `bad=0` correctness throughout,
  not correctness bugs.
- `13dd00f` / `40b5219`'s bench.sh suite-list changes are bookkeeping,
  not bugs (the label half of `40b5219` is BUG-UNTESTABLE above).

## Final recorded run

Command: `bash tests/props/run_props.sh` — **exit status 0** (2026-11-29).

```
PASS quic onCrypto reject sweep (8 wrap/oversize pairs, no writes) bad=0
PASS quic onStream reject sweep (8 wrap/oversize pairs, no writes) bad=0
PASS quic frames STREAM/CRYPTO length past packet end rejected, valid frame accepted bad=0
PASS quic ackSpan clamped to sent packet numbers bad=0
PASS quic ACK range count capped at 256 bad=0
PASS quic PTO rearmed on ACK (fc3f20a) bad=0
props_quic total_bad=0
PASS props_quic (all properties, total_bad=0)
PASS ed25519 identity forgery: plain accepts, verifyStrict rejects
PASS ed25519 verifyStrict small-order A x R sweep (64/64 rejected) bad=0
PASS ed25519 verifyStrict honest signatures sweep (32/32 accepted) bad=0
props_edstrict total_bad=0
PASS props_edstrict (all properties, total_bad=0)
PASS compiler live values survive 500 syscalls (10 live regs, RA)
PASS compiler folded-base tail stores across non-tail calls (4096 slots) bad=0
props_compiler total_bad=0
PASS props_compiler default (all properties, total_bad=0)
PASS compiler live values survive 500 syscalls (10 live regs, RA)
PASS compiler folded-base tail stores across non-tail calls (4096 slots) bad=0
props_compiler total_bad=0
PASS props_compiler --no-ra (all properties, total_bad=0)
PASS effects_jmp_ok (accepted; stdout = A,B,C,C)
PASS effects_jmp_bad rejected: lsc: effect-safety: lsc_main: result does not depend on the last effect — that effect's result is unused (it may be dropped or reordered)
PASS split-ELF: no RWE LOAD segment (2 LOAD segments)
```
