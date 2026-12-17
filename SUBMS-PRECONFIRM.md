# Sub-millisecond preconfirmation on the test cluster — design

*Design only, Nov 29, 2026. Nothing in this document is built, measured on
the cluster, or running anywhere. Numbers are one of three kinds and are
labelled as such: **(repo)** measured in this repository and cited,
**(premise)** the design targets this spec is written against — to be
confirmed or refuted by the measurement plan in §5, and **(vendor)**
published figures for the timing hardware class, not measured here.*

*Scope: the 200-peer Lean-client test cluster on a switched LAN/metro
fabric. This is not a mainnet design. The mainnet voting path
(PHASE5-SLICE2.md) submits votes over HTTPS RPC on a 30 s cadence and is
deliberately fail-closed; nothing here changes it.*

## 0. Definitions — what "sub-millisecond confirmation" can honestly mean

Sub-millisecond **finality** across 200 peers is not physical. Finality in
any Tower/Alpenglow-family protocol needs at least two voting rounds over
the full peer set plus fanout of the block itself; even at LAN latencies
that is several milliseconds before the slowest quorum member's second
vote is observable everywhere. Anyone claiming sub-ms finality at this
peer count is measuring something else.

The target of this design is sub-millisecond **optimistic
preconfirmation**:

1. The leader executes a transaction as its block streams out.
2. Peers execute speculatively on the partial block (§3).
3. Peers vote on the erasure-recovered block prefix (§3).
4. When votes totalling a quorum (≥ 2/3 of cluster stake; 134 of 200 at
   equal weight) are observable, the transaction is **preconfirmed**.

A preconfirmed transaction can still be orphaned: if the block it rode in
loses the fork choice, the preconfirmation is void. Finality trails
asynchronously behind preconfirmation (second vote round / Tower lockout
depth, exactly as today) and is the only state a client may treat as
irreversible. Preconfirmation is a latency product for the common case
(the leader's block wins), not a safety claim.

Design parameters **(premise)**:

| Parameter | Value |
|---|---|
| Peers | 200 |
| Block data rate | 600 Mbps sustained (cluster stress provisioning, not a claim about any live network) |
| Fabric | switched Ethernet, single site / metro, ≤ 3 relay hops to the farthest peer |
| Preconfirmation target | p50 < 1 ms from leader execution to observable quorum |
| Finality target | none in this spec — trails asynchronously, as today |

## 1. The latency budget — where the millisecond goes

### 1.1 Serialization is the real enemy

At 600 Mbps, clocking bits out of one link dominates everything:

| Payload | Bits | Time at 600 Mbps |
|---|---|---|
| 1 vote transaction **(repo)** | 281 B | ~4 µs |
| 1 shred (~1,228 B) | ~9.8 Kb | ~16 µs |
| 1 MB of block data | 8 Mb | **~13.3 ms** |
| One 400 ms slot's worth at full rate | 240 Mb (30 MB) | 400 ms (by construction) |

A block therefore cannot be shipped serially and *then* processed: any
design that waits for block-complete before verifying or executing is
dead by an order of magnitude before networking is even considered. The
only viable shape is streaming (§3): shreds leave the leader as they are
produced, and every downstream stage works on the prefix that has
arrived so far.

Per-shred serialization is the good news: ~16 µs at the provisioned rate,
~10 µs on a 1 GbE link, ~1 µs on 10 GbE. A pipeline whose stages key off
individual shreds never waits on the 13 ms figure; only a stage that
keys off the *whole block* does.

### 1.2 Propagation and fanout

One-way propagation on the fabric **(premise)**:

| Path | One-way latency |
|---|---|
| Kernel-bypass UDP/QUIC (XDP/DPDK-class, busy-poll, HW timestamps) | ~20–50 µs |
| Stock kernel UDP sockets under load | 100+ µs — over budget before anything else runs |

The leader must not push 600 Mbps × 200 peers (120 Gbps of egress — no
single node has it). Fanout is a relay tree, Turbine-style: the leader
sends each shred to a small fanout set (8 here), each recipient relays
onward. Depth for 200 peers at fanout 8 is ⌈log₈ 200⌉ = 3 hops, so the
farthest peer sees a shred ~60–150 µs after the nearest, and per-node
egress stays at roughly the block rate, not 200× it.

### 1.3 Signature verification

**(Premise, to be measured in step 3 of §5):** batch ed25519
verification sustains ~2–3 µs per signature amortized. Consequences:

- A 1,000-transaction block is ~2–3 ms of verification on one core —
  longer than the entire preconfirmation budget. Verification must be
  sharded across cores and run *in parallel with shred arrival*, so by
  the time the erasure threshold is reached, the arrived prefix is
  already verified. Verification as a serial stage after receipt is the
  13 ms mistake repeated in CPU form.
- Votes are not free either: a quorum is 134 signatures. Verifying them
  is ~0.3–0.4 ms of single-core batch work — a material slice of the
  budget, so vote verification is sharded/batched exactly like
  transaction verification, and starts on the first vote, not the 134th.

### 1.4 The vote round

A vote is 281 B **(repo: PHASE5-VOTING.md, the signed vote transaction
this client already builds)**. On the fabric it is one round trip:
~100–300 µs **(premise)** including the remote peer's
verify-and-execute-prefix work. Votes travel a **separate priority
lane** (dedicated queue/port, strict priority over block data): a vote
queued behind 30 MB of shred traffic is a vote that arrives next slot.

### 1.5 Budget roll-up (median peer, per transaction)

| Stage | Budget |
|---|---|
| Shred stream: leader → this peer (≤ 3 hops, pipelined) | 60–150 µs |
| Erasure threshold reached (overlaps the row above) | ~0 marginal |
| Batch verify of arrived prefix (parallel, off critical path) | ~0 marginal if sharding keeps up |
| Speculative execution of the prefix | 50–300 µs (workload-dependent; §4) |
| Vote out + quorum votes in (priority lane) | 100–300 µs |
| Quorum signature verification (sharded, incremental) | 50–150 µs |
| **Total** | **~300–900 µs** |

The budget closes at p50 under the premises — and only under them. Every
premise row is a measurement in §5, not an assumption to lean on.

## 2. Timing architecture — why this document exists

The trigger for this design: on the test cluster, block execution delay
has fallen **below NTP jitter**. That inverts the usual relationship —
the clock is now the least precise component in the consensus loop.

### 2.1 The NTP problem

Stock NTP discipline holds offsets in the ~1–10 ms class on a LAN
**(vendor/typical)**; even a well-tuned chrony on a quiet LAN sits at
tens of µs, at or above several stage budgets in §1.5. Consensus is
full of local-clock decisions:

- when a leader's slot begins and ends (handoff),
- timeout and view-change timers,
- how long a peer waits before concluding a leader is dead.

With ms-class peer disagreement, peers disagree about slot boundaries
by more than the entire execution time of the block. The symptoms —
spurious view changes, leaders apparently "late", votes apparently
"early" — present as network or execution faults and send debugging in
exactly the wrong direction. (Tower lockouts themselves are slot-based
arithmetic — PHASE5-SLICE2.md's `SolTower` never reads a wall clock —
so lockout *safety* is not at risk; it is scheduling and timeouts that
degrade.)

### 2.2 The PTP stack

- **Grandmaster:** GNSS-disciplined PTP (IEEE 1588) grandmaster,
  ~25–50 ns to UTC while locked **(vendor)**.
- **Holdover:** a Rubidium oscillator disciplines the grandmaster
  through GNSS outages. A disciplined Rb's residual frequency offset
  (~10⁻¹¹ class) integrates to **< 1 µs of time error over 24 h** of
  holdover **(vendor)** — three orders of magnitude inside the §1
  budget even after a full day without sky.
- **Distribution:** PTP with **hardware timestamping end to end** —
  NIC PHCs on every peer, a boundary clock per rack, `ptp4l` for the
  PTP state machines and `phc2sys` to discipline each host clock from
  its PHC. Expected peer-to-peer sync on the LAN: **10–100 ns**
  **(vendor/typical for HW-timestamped PTP)**.
- **Fallback:** software timestamping (~1–10 µs sync) if a NIC lacks a
  usable PHC. Documented here so a fallback is a known 100× degradation
  with a name, not a silent one.

### 2.3 What sub-µs sync buys

It removes timing as a variable. Slot handoffs happen when the schedule
says; timeouts fire on real silence, not clock skew; and — the point
for a *test* cluster — any jitter still visible in the §1.5 stages is
real signal about the network and the pipeline, attributable to a
stage, instead of clock noise smeared across all of them.

## 3. Pipeline design

One direction of flow, every stage streaming:

```
leader:  produce shreds ──► FEC encode (Reed–Solomon, per FEC set)
                              │  tree relay, fanout 8, ≤ 3 hops
peers:   shreds arrive ──► batch verify (sharded, per-shred batches)
                       ──► speculative execute on verified prefix
                       ──► at erasure threshold: vote (priority lane)
leader + all: votes arrive ──► incremental quorum tally + sharded verify
                       ──► quorum observable ⇒ PRECONFIRMED
                       ──► (async) second round / lockout depth ⇒ FINAL
```

Rules that make the pipeline honest:

- **Erasure threshold, not block-complete.** FEC sets are Reed–Solomon
  (32 data + 32 coding shreds per set, Solana-style): a set is
  recoverable from any 32 of its 64 shreds. A peer votes when the sets
  covering the executed prefix are recoverable — ~50% arrival — not
  when the last shred lands.
- **FEC instead of retransmission.** A lost shred is reconstructed from
  coding shreds at zero added latency. A retransmission costs timeout
  detection plus a round trip — the entire budget, spent on one packet.
  The price of FEC is ~2× shred bandwidth, already inside the 600 Mbps
  provisioning.
- **Speculative execution is fork-scoped.** Execution runs against the
  arriving block's fork only; results commit if and only if that block
  wins fork choice. A preconfirmation issued on a losing fork is void,
  and state from the losing fork is discarded wholesale — never merged.
- **Verification precedes execution, always.** A peer executes only
  shreds whose signatures have verified. Speculation is about
  *ordering* (execute before the block is complete/final), never about
  skipping verification.
- **Votes never queue behind data.** Separate lane, strict priority,
  §1.4.

## 4. Relation to `aeyakovenko/lean-svm`

Surveyed 2026-11-29 (shallow clone, README + tree read; claims below
are only what was actually read there).

**What it is:** a native Lean 4 → Solana sBPF v3 *compiler toolchain*.
It compiles Lean 4 programs from LCNF IR directly to sBPF ELF `.so`
binaries (zero heap, no LLVM), with a formally verified translation
validator and 107 public kernel-checked compiler-soundness theorems
(0 `sorry`, per its README). Same toolchain as this client:
`leanprover/lean4:v4.36.0`. Its examples are on-chain programs (Noop,
Counter, Vault, AMM, Lending, DutchAuction, BondingCurve) benchmarked
on LiteSVM 0.18.2 against hand-rolled `#![no_std]` Rust.

**What it is not:** a validator execution engine. There is no accounts
database, banking stage, scheduler, or block executor in the repo; its
`LeanSVM/Runtime.lean` is a pure functional `SvmState` *verification
model* for proving program properties, and its `svm-runner/` is a
LiteSVM-based test/benchmark harness. It does not execute blocks, and
nothing in it changes this spec's §1 budget directly.

**Why it is relevant anyway:**

- The exec stage in §3 executes *programs*; lean-svm is how verified
  Lean programs become the sBPF those stages run. Its published
  per-program overhead is small — the README attributes ~100–400 CU of
  a transaction's LiteSVM total to the LeanSVM program itself (the rest
  is CPI/native-program cost) — which is consistent with this spec's
  working assumption that per-program execution is *not* the bottleneck
  at cluster scale; signature verification and data movement are.
- Its CU figures are LiteSVM measurements of small standalone programs.
  They say nothing about whole-block execution throughput, and this
  spec does not use them as if they did. The §1.5 execution row stays
  workload-dependent until step measurements exist.
- If a Lean-native block executor is ever built for this client, the
  `SvmState` model is the obvious semantic anchor for it — a
  proof-carrying definition of what execution means, in the same
  language and toolchain as the rest of the client.

## 5. Order of attack — each step measurable against the last

No step proceeds on the previous step's promises; each has a number
that must be produced before the next begins.

1. **Timing first.** Deploy the §2.2 stack (grandmaster, Rb holdover,
   boundary clocks, PHCs, `ptp4l`/`phc2sys`). Measure the peer-skew
   distribution across all 200 peers (PHC offsets + HW-timestamped
   ping-pong cross-check). *Acceptance: p99 peer skew < 1 µs, target
   < 250 ns; holdover drill — GNSS disconnected 1 h, skew stays
   < 1 µs.* Until this passes, all other latency measurements are
   uninterpretable.
2. **Streaming shreds + vote at threshold.** Implement §3's relay tree,
   FEC, and threshold voting (no speculative execution yet — vote on
   the recovered block, execute after). Measure time-to-threshold and
   time-to-vote per peer. *Acceptance: p99 time-to-threshold
   < 300 µs at full 600 Mbps load.*
3. **Parallel batch verify.** Shard verification across cores, keyed to
   shred arrival. Measure sustained µs/signature at batch sizes
   64 / 256 / 1024 on the cluster's actual CPUs, for both transaction
   and vote signatures. *Acceptance: verify keeps pace with 600 Mbps
   ingress using ≤ half the cores — i.e. the §1.3 premise is confirmed
   or the budget in §1.5 is revised with the real number.*
4. **Speculative execution + single-round preconfirmation.** Turn on
   fork-scoped speculative execution and the §0 quorum rule. Measure
   the end-to-end histogram: leader execution → observable quorum.
   *Report p50 / p99 whatever they are; the design target is p50
   < 1 ms. Also measure the preconfirmation invalidation rate (share of
   preconfirmed transactions whose block loses fork choice) — a
   preconfirmation that is wrong often is worse than none.*

## 6. Open questions and risks

- **Metro vs single-room.** §1.2's numbers assume ≤ 3 hops on one
  fabric. If the 200 peers spread across sites, propagation alone
  (~5 µs/km one-way in fibre, plus switching) re-opens the budget;
  the design would need the quorum rule revisited (preconfirm on a
  local sub-quorum, finality global). Out of scope until the cluster's
  physical layout is fixed.
- **Leader egress under FEC.** FEC doubles shred traffic; with fanout
  relay the leader's own egress is ~2× the block rate (~1.2 Gbps) —
  the leader NIC is a sizing constraint, not an afterthought.
- **Speculation waste.** On contested forks, speculative execution of
  losing blocks burns the CPU that verification also needs. Step 4's
  invalidation-rate measurement decides whether speculation is gated
  (e.g. only on the current fork-choice leader's blocks).
- **Clock failure modes.** A grandmaster fault must fail *loud*:
  peers whose measured skew exceeds a bound (say 10 µs) stop voting
  rather than voting on a bad clock — the timing equivalent of this
  client's fail-closed vote loop.
- **Nothing here is a safety argument.** Preconfirmation inherits the
  underlying fork choice's safety; this spec changes latency, not the
  trust model.

## Sources

- This repo: PHASE5-VOTING.md (vote transaction, 281 B signed),
  PHASE5-SLICE2.md (Tower semantics, mainnet vote loop posture),
  PHASE3-GOSSIP.md (existing gossip work this pipeline would sit
  beside).
- `github.com/aeyakovenko/lean-svm` — README and repository tree as of
  2026-11-29 (compiler architecture, LiteSVM benchmark tables, proof
  inventory, `leanprover/lean4:v4.36.0` toolchain).
- IEEE 1588 (PTP) and GNSS-disciplined Rb oscillator figures are
  vendor/typical values for the hardware class, labelled as such
  wherever used; step 1 of §5 replaces them with measured ones.
