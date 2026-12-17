# Dark Pool — formal properties (D-series)

Companion to `aristotle/README.md` + `lean-client_spec.md` (the
L-series, 2026-11-27). This file covers the Dark Pool PoC
(`Poc/DarkPool.lean`, branch `poc-darkpool`): a Lean model of the
Dark-Pool-main design — hash-committed orders, off-chain matching
with price-time priority, gated settlement — with clawd-tee
modeled as the matcher-environment boundary (state separation
between commitments and reveals; no attestation is modeled).

Every property is grounded in the real Lean functions. Status is
stated per property: **PROVED HERE** (kernel-checked in the shipped
module, zero `sorry`, zero `native_decide`), **TRIAL** (also
carried into `DarkPoolAristotle.lean` with `sorry` for Aristotle
to re-derive), **ASSUMPTION** (relied on, not proved), or **OPEN**
(not yet stated/proved).

## The properties

- **D1 — Settlement conservation.** For any state and any accepted
  settlement, `totalBase` and `totalQuote` (free balances + resting
  escrow) are unchanged: no value is created or destroyed,
  including close-out refunds.
  `Poc.DarkPool.settle_conservation`; composed forms
  `settle₂_conservation`, `applyFills_conservation`,
  `commitOrder_conservation`, `cancelOrder_conservation`,
  `submitOrder_conservation`. **PROVED HERE · TRIAL (T3, T7).**

- **D2 — Fill bounds.** A settled fill is positive and never
  exceeds either side's committed quantity:
  `sFill + s.filledSell ≤ s.sellAmt`,
  `bFill + b.filledSell ≤ b.sellAmt`. Proposed fills from the
  matching pass are positive and bounded by the incoming order's
  remaining base. `verifyFill_facts`, `matchList_fills_bounded`,
  `matchStep_spec`. **PROVED HERE · TRIAL (T2, T4).**

- **D3 — Slippage respect.** A settled fill satisfies both
  proportional inequalities of the design's settlement circuit:
  `sFill · s.minBuy ≤ bFill · s.sellAmt` (seller gets at least its
  floor rate) and `bFill · b.minBuy ≤ sFill · b.sellAmt` (buyer
  pays at most its ceiling rate). Components of
  `verifyFill_facts`. **PROVED HERE · TRIAL (T2).**

- **D4 — Price-time priority (model form).** The candidate list is
  a permutation of the resting book sorted by the priority key —
  limit rate compared as exact cross-products, ties by arrival
  sequence (`sortCands_perm`, `sortCands_sorted`); the matching
  pass walks it in order, each step's fill bounded by and
  exhausting the remainings (`matchStep_spec`); and after the
  pass, if the incoming order is still active, every still-active
  opposite-side order left in the book fails to cross it — the
  engine never leaves a matchable pair unmatched
  (`matchList_no_skip`; end-to-end form `pipeline_no_skip` in
  `proofs/DarkPoolInvariants.lean`). **PROVED HERE · TRIAL (T5, T6).**

- **D5 — Settlement opens the commitments.** Whenever `settle`
  succeeds, both orders' stored reveals hash (under `commitOf`)
  to exactly the hashes in their stored commitments, the
  commitments are active, and the commitment users match the
  order users. `settle_opens` (from `settle_some_facts` +
  `verifyFill_facts`). **PROVED HERE.**

- **D6 — Commitment binding (encoding level).** The commitment
  preimage encoding is injective: equal preimages give equal id,
  user, side, sell amount, min-buy amount, expiry, and equal salt
  bytes (`preimage_inj`); orders differing in any committed field
  have distinct preimages (`distinct_terms_distinct_preimage` in
  `proofs/DarkPoolInvariants.lean`). **PROVED HERE · TRIAL (T1).**

- **D7 — Hash-level binding.** Distinct committed terms have
  distinct commitment hashes. This is D6 composed with the
  collision resistance of SHA-256. **ASSUMPTION** — stated, not
  proved; it is the same assumption the production design makes
  about Poseidon.

- **D8 — Order invariant preservation.** A resting order's
  well-formedness invariant (validity + fill counters bounded by
  the committed amounts) is preserved by settlement.
  `orderInvariant`, `settle_invariant`. **PROVED HERE.**

- **D9 — Batch-atomic settlement.** All-or-nothing settlement of a
  whole fill batch (the model's `applyFills` is sequential with
  skip-on-reject, matching the design's engine flow; an atomic
  variant is a design extension). **OPEN** — not modeled.

- **D10 — Poseidon commitments.** The production design commits
  with Poseidon (ZK-circuit-friendly); the model substitutes this
  repo's SHA-256. A Poseidon-parameterized variant of D5/D6 is
  blocked on a Lean Poseidon implementation. **OPEN.**

## What is deliberately out of scope

- The Groth16 circuit of the original design: not reproduced, in
  Lean or anywhere else in this package. The Lean theorems verify
  the matching/settlement *rules* at model level.
- TEE attestation (clawd-tee): modeled as a boundary only.
- On-chain execution: no Solana program is run or modeled at the
  instruction level; the model is the program's *specification
  shadow* (accounts → state components, instructions →
  transitions), in the style of the other PoCs.
