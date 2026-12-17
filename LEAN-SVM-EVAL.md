# lean-svm integration evaluation — should toly's Lean→sBPF compiler join this client?

*Evaluation only, Nov 29, 2026. No code in this repository was changed, no
dependency was added, nothing was committed. Claims are labelled:
**(measured)** reproduced or read directly during this evaluation,
**(upstream)** stated in lean-svm's README/docs and not independently
reproduced here, **(estimate)** my sizing/judgement, stated as such.*

*Subject: `aeyakovenko/lean-svm` at `0b534f9d` (main, 2026-11-28). Our
client at its current master. Both pin `leanprover/lean4:v4.36.0` —
verified from both repos' `lean-toolchain` files **(measured)**.*

## 0. Recommendation, up front

**Run one bounded spike first (Spike S1, §6). Do not integrate into the
client proper yet; do not merely watch either.**

The toolchain is real and works on this VM today (§1). But the upstream
repo is **4 days old, 25 commits, one author** **(measured)**, its own
README says "educational & research purposes only — not audited for
production use" **(upstream)**, and it broke its own surface within its
first 72 hours (sBPF v0 purged, v3-only migration). Integrating now means
tracking a daily-moving target. Watching only, on the other hand, wastes
a verified fact: this is the *only* existing path by which any of our
Lean PoCs could ever become a deployable on-chain program, the toolchain
pin matches ours exactly, it has **zero dependencies**, and its build
plus an end-to-end ELF compile succeeded here in minutes. The spike in
§6 buys the missing information — what a real program of ours costs to
express in its idiom — at a two-day timebox, on a scratch copy, with the
upstream commit pinned.

## 1. What lean-svm is, measured

- A native Lean 4 → Solana sBPF **v3** compiler: it reads a named
  declaration's monomorphic LCNF from a built module's environment and
  emits a complete ELF64 `.so` (Lower → Optimize → Validate → RegAlloc →
  CodeGen → Peephole → ELF), plus a `LeanSVM` library: ABI types, an
  executable program model (`Runtime.lean`), account-input parsing
  (`Input.lean`), checked 128-bit math (`Math.lean`), SPL/System CPI
  builders (`CPI.lean`), pure SHA-256. **(measured — source read)**
- Consumed two ways: as a CLI (`lake exe lean-svm build <Module>
  <entrypoint> -o out.so`, run inside a Lake project whose modules are
  already built) and as a Lake library dependency (`lean_lib LeanSVM`,
  `lake-manifest.json` has `"packages": []` — zero dependencies).
  **(measured)**
- **Build verified on this VM:** clean `lake build` of the whole repo —
  81 jobs, exit 0, 3m58s on this 1.5-CPU box, all proofs included.
  **(measured)**
- **End-to-end compile verified:** `Examples.Counter` → 1,256-byte ELF,
  115 instructions; `Examples.Amm` → 11,136-byte ELF, 1,350 instructions;
  ~2 s per program. Both sizes match the README's published table
  *exactly*, and `file` confirms ELF 64-bit eBPF shared objects.
  **(measured)** Executing those ELFs under LiteSVM was **not** re-run
  here (the `svm-runner` Rust harness needs a heavy crates build); the
  README's LiteSVM numbers are therefore **(upstream)** for execution,
  but the byte-size agreement is independent corroboration that the
  compiler here is the compiler that produced their table.
- Zero `sorry`, zero custom `axiom` declarations in the tree (grep —
  the only hits are doc comments claiming exactly that). `Proofs.lean`
  holds 171 theorems total (README: 107 public). **(measured)**
- License: **Apache-2.0**. **(measured)** No licence friction with this
  repo.
- Churn: repo created 2026-11-25; 25 commits, all by Anatoly Yakovenko,
  through 2026-11-28; 54 stars / 8 forks at check time. Velocity is a
  feature (it's improving fast) and a risk (single author, no releases,
  no tags, API surface — parse functions, intrinsic set, supported-op
  tables — still moving daily). **(measured)**

## 2. The input contract — what a program must look like

This is the part that decides Shape A, so it is stated precisely.

An entrypoint is `def entrypoint (input : Ptr) : SolanaM Unit`, where
`Ptr = UInt64` is the raw ABI v1 input-buffer address and `SolanaM` is a
state monad over `SvmState` (flat byte-addressed memory as a *ghost* —
erased at codegen). Accounts are consumed with `Input.parseN` /
`parseStrictN` cursor parsers; all state lives in account data bytes at
fixed offsets; arithmetic is `UInt8/16/32/64` (plus a scalar-`Nat`
subset, below). Effects available are exactly the `@[noinline]`
intrinsics in `Runtime.lean` (raw loads/stores, stack alloc, log,
memcpy/memset/memcmp, SHA-256, clock sysvar, `sol_invoke_signed_c`) —
anything else is rejected **fail-closed**: `Lower.lean` throws on
dynamic closure calls, non-tail recursion, local closures that aren't
`@[inline]`d or top-level, unknown/external callees, and extern
declarations (`mayFailCheck` rejects unknown callees rather than
guessing). **(measured — source read)**

Three contract details with teeth:

1. **`Nat` is silently u64.** `Nat.add/sub/mul/div/mod` and comparisons
   *are* lowered — to 64-bit machine ops (sub is saturating). A `Nat`
   in program code is not arbitrary precision on-chain; it is a u64
   with Lean's notation. Any theorem proven over true `Nat` semantics
   does **not** transfer to the compiled artifact unless the values are
   separately proven to stay in range. **(measured — `Lower.lean`
   scalar-Nat table)**
2. **`Nat.sqrt` has no lowering.** The supported surface has
   `Math.isqrt64` for `UInt64` only. **(measured)**
3. **`partial def` is outside the contract.** Program code must be
   total, structural, tail-recursive-at-most. (Our client tree contains
   ~125 `partial def`s across `prog/`/`Poc/` — normal for client code,
   disqualifying for program code.) **(measured)**

## 3. Test case: could our `Poc/Amm` compile today?

**No — not as written, and not close. It would be a rewrite, not a
port.** **(measured — `Poc/Amm.lean` read in full)**

| Aspect | Our `Poc.Amm` | lean-svm contract | Gap |
|---|---|---|---|
| Shape | Pure `Pool → Pool × Nat` functions over a Lean structure; demo `main` in `IO` | `entrypoint (input : Ptr) : SolanaM Unit` over ABI bytes | No entrypoint, no account parsing, no instruction dispatch, no serialization — all new code |
| Arithmetic | Unbounded `Nat` throughout; flagship theorem proven over true `Nat` | `Nat` lowers to wrapping/saturating u64 | Semantics diverge at realistic magnitudes: `rOut * amtInAfterFee` with reserves/inputs ~10¹² lamport-scale units is ~10²⁴ > 2⁶⁴ ≈ 1.8×10¹⁹. The k-theorem would need re-proving under an explicit range invariant or a `mulDiv64` (128-bit) reformulation |
| First deposit | `Nat.sqrt (a0 * a1)` | No `Nat.sqrt` lowering; `isqrt64` only | Rewrite to `UInt64` + `isqrt64`, re-prove positivity |
| Value transfer | None — reserves are abstract numbers; tokens never move | SPL Token / Token-2022 CPI via `CPI.lean`, PDA vaults | The entire token layer is new (their `Examples.Amm` shows the shape: 10–11 accounts per instruction, vault PDAs, `transfer_checked`) |
| Proofs | 4 theorems over the `Nat` model, incl. full-generality `swap_k_nondecreasing` | Theorems must be stated over `SvmState` byte memory (`SolanaM.runEntry … s`) | Re-proof, not reuse. Their examples show the cost: proof sections are roughly half of each example file |

The strongest single data point in this whole evaluation cuts both
ways: **lean-svm already ships `Examples/Amm.lean`** — a 318-line
multi-token (SPL + Token-2022) constant-product AMM with
`amm_swap_preserves_k` and `amm_swap_never_drains_reserve` proven over
`SvmState`, which compiled here to an 11,136-byte ELF in ~2 s.
**(measured)** So the *destination* is proven reachable — and our PoC's
marginal contribution as a compile target is mostly its different fee
model (fee on input, full input to reserves, min-proportional +
sqrt first deposit), not the AMM concept. The other PoCs grade worse as
targets: `Poc/Perps` uses `partial def`; `Poc/X402` is an HTTP payment
flow, not an on-chain program shape at all; `Poc/Airdrop` (Merkle
claims) is a plausible second target; `Poc/Swap` is client-side routing
by design.

## 4. Candidate integration shapes, graded

### A. Compiler for Lean-written on-chain programs — **B+ (the prize; gated on the spike)**

*What it takes:* programs written (or rewritten) in the §2 idiom in a
separate Lake package that depends on a pinned lean-svm; compile via
its CLI; test on LiteSVM via a `svm-runner`-style harness; deploy
through the normal loader path. Client proper untouched.
*What it buys:* the only path from "Lean PoC demo" to "deployed,
kernel-proven sBPF program." Nobody else has this; our PoCs currently
can never deploy at all.
*Risks:* upstream churn (daily; pin the commit, vendor if needed);
the rewrite-not-port cost per program (§3); README's own
not-audited/educational disclaimer — compiled output that custodies
real funds needs independent audit regardless of proofs, because the
proofs cover the model, and the model↔Agave boundary (ABI layout,
syscall behaviour) is itself only as good as `Runtime.lean`'s fidelity.
CU/size claims vs Rust are **(upstream)** beyond the two sizes verified
in §1.

### B. `SvmState` as reference semantics for differential testing / FV — **A− (adoptable now, lowest risk)**

`Runtime.lean` is a *library* artefact, independent of the compiler:
`SvmState` (flat memory, logs, mock clock fields, pluggable CPI
handler), the `SolanaM` monad, and `runEntry` are ordinary total Lean
definitions — **executable as-is** in the kernel/`#eval` sense for
running a program model against a constructed memory image and
comparing outcome + final memory against LiteSVM/Agave on the same
inputs. It is a model an executor would *refine against*, not an
executor (§5). Importing it costs one zero-dependency Lake require on
the same toolchain pin and ~4 minutes of build. **(measured)**
*Buys:* a machine-checked semantic anchor for the Aristotle/FV thread
(prep package already in `aristotle/`), a differential oracle for any
program we compile under Shape A, and the natural specification layer
if an execution engine is ever attempted. *Risks:* model fidelity is
upstream's claim — the CPI handler models System (3 ops) and SPL
Token/2022 (4 ops) and returns error for everything else; treat it as
*their* semantics until differential testing says otherwise. That
testing is precisely the use.

### C. Syscall-model reuse — **B (real, but rides on B)**

The syscall models (`sysSha256`, `sysMemcmp`, clock, the CPI handler
with its write-protection predicate) are self-contained definitions
inside `Runtime.lean`/`CPI.lean` — reusable exactly to the extent we
import the library (Shape B); there is no separate cherry-pick that
doesn't drag `SvmState` along, nor should there be: their value is
that programs and proofs share them. Standalone grade lower than B
only because the reuse is not independent.

### D. No integration — watch only — **insufficient**

The 10-minute toly watch already covers upstream movement (lean-svm
was added to it 2026-11-29). Watch-only would be the right answer if
the toolchain didn't build here, or the pin mismatched, or the licence
conflicted. None of those held. **(measured)**

## 5. Should we build a Lean execution engine?

Short answer: **not a general one, not now.** lean-svm changes the
*specification* side of that question substantially and the
*engineering* side barely at all.

**(1) What `SvmState`/`Runtime.lean` actually is.** Three distinct
artefacts, often conflated:

- `SvmState` + `SolanaM` + `runEntry`: an **executable model of one
  program invocation** against flat byte memory — you can run it in
  Lean today, including its built-in CPI handler for the System/SPL
  subset. But memory is `UInt64 → UInt8` as nested function updates:
  every store wraps the previous function, so reads degrade with write
  count. It is a specification that happens to evaluate — fine for
  proof and test vectors, orders of magnitude too slow and too
  memory-hungry to execute blocks. **(measured)**
- `Compiler/Proofs.lean`'s `MachState` + `execInsn` + `execProg`: a
  **fuel-bounded interpreter for the compiler's symbolic instruction
  type** (labels, not decoded ELF bytes), built to prove compiler
  passes correct. It has no syscall dispatch (call-type instructions
  fall through unmodelled), no CU metering, no account layer.
  **(measured)**
- Execution in lean-svm's own workflow happens in **Rust LiteSVM**
  (`svm-runner/`). Upstream executes nothing in Lean beyond the model.
  **(measured)**

So: an executor would **refine against** these models, not reuse them
as its runtime. That is still valuable — a proven refinement target is
the difference between "a fast interpreter we hope is right" and "a
fast interpreter with a theorem" — but the theorem work (refinement
proofs between an efficient Array/ByteArray-based machine and
`MachState`/`SvmState`) is itself a major line item, not a by-product.

**(2) What an engine needs that neither repo has today** — sizes are
**(estimate)**, calibrated against Agave/LiteSVM component scale:

| Missing piece | State today | Honest size |
|---|---|---|
| ELF loader + sBPF verifier (the Agave verifier alone is a large, subtle component) | lean-svm *emits* ELF; nothing in either repo loads, verifies, or relocates it | Months; the verifier is the single riskiest component in SVM |
| Bytecode decode → executable form | ISA model + encoder exist; `execProg` runs the *symbolic* IR with O(program) label lookup per jump | Weeks for a correct indexed interpreter; months for one worth benchmarking |
| Performant state (accounts DB, copy-on-write, rent, locking) | Nothing builds the ABI v1 input buffer from accounts; `SvmState` is per-invocation flat memory | Months |
| Syscall layer | ~8 modelled (log, mem ops, sha256, clock, invoke) vs Agave's ~40+: curve ops (ed25519/secp256k1/secp256r1, alt_bn128), poseidon, blake3, PDA derivation, full sysvars, return data, realloc… | Days–weeks *each* for the crypto syscalls, model + proofs. (Our `prog/crypto` — ed25519, x25519, sha2 — is a genuine head start on the primitives.) |
| CU metering | Absent entirely (`sysLogComputeUnits` is a no-op stub) | Weeks to add to an interpreter; re-proof if it must be verified |
| Native/builtin programs | `defaultCpiHandler` models System (3 ops) + SPL Token/2022 (4 ops) as *proof models*; no full System (~11 ix), full SPL (~30 ix), Compute Budget, BPF Loader, Vote/Stake | Months–quarters for LiteSVM-class coverage |
| Transaction/block layer (sigverify batching, fee collection, banking) | **Partially ours already** — see (3) | The gap is the banking stage specifically |

A LiteSVM-class Lean engine is a multi-quarter project, plausibly
multi-person-year to be *useful*, and — decisive context — an
interpreted Lean VM is never the sub-millisecond execution path
(SUBMS-PRECONFIRM.md's budget is native-code territory; this client's
performance story is `lsc`'s native codegen). The defensible niche for
Lean execution is a **verified differential oracle**: slow, obviously
correct, used to check the fast thing. That is Shape B with an
interpreter refinement attached — a phase-2 decision, not a phase-1
build.

**(3) What our client already covers around execution.** The layers
*around* an executor are substantially ours **(measured)**: `prog/`
(~10,100 LOC) has QUIC (`prog/quic`), gossip (`prog/gossip`), crypto
(ed25519, x25519, SHA-2 family, HKDF, AES-GCM), transaction parsing
(`prog/solana/tx.lean`), Tower consensus and voting
(`tower.lean`, `vote.lean`, `main_vote.lean`), and `lsc` is a working
Lean→native compiler with its own ELF writer (`Lsc/`, ~1,700 LOC).
What is missing is exactly and only the middle: **load program →
execute against accounts → meter → write back**. Neither repo has it;
lean-svm supplies the *semantics* for that middle, not the middle.

*Effect on the recommendation:* none for phase 1 — the engine question
is a reason Shape B (adopt the semantics) ranks so high, and a reason
to keep the spike's scope at program compilation, not engine work.

## 6. The spike (exact)

**Spike S1 — credit program first** (see §7 for why the workload is
the credit tokenizer, not the AMM):

1. Scratch clone of this client (not master); add lean-svm as a
   **path dependency pinned at `0b534f9d`**; confirm `import LeanSVM`
   builds green alongside the client on the shared v4.36.0 pin.
2. Write a minimal credit-token program in the §2 idiom — issue /
   transfer / redeem over `SolanaM`, SPL-backed, with the two
   conservation theorems of §7 stated over `SvmState` — in a scratch
   package, *not* in `Poc/`.
3. Compile it to ELF with the lean-svm CLI; execute
   issue → transfer → redeem under LiteSVM (svm-runner-style harness);
   record CU and `.so` size next to the outcome.
4. Timebox: **2 days.** Success = all three steps green with the
   theorems kernel-checked. Failure at any step is a result: it prices
   Shape A honestly, which is the point.

**Decision criteria that would change the recommendation:**
- Spike green + upstream tags a release, slows to weekly-or-slower
  churn, or gains a second active maintainer → promote Shape A to a
  real integration (separate programs package, pinned dep).
- Spike shows the Nat-range re-proof or CPI surface makes our program
  shapes uneconomic → Shape B only (semantics/differential testing),
  revisit in a quarter.
- Upstream abandons the v4.36.0 pin, archives, or breaks the
  `SolanaM` surface incompatibly twice → drop to watch-only (D).
- A concrete need for off-chain execution with proofs (e.g. the credit
  system needing verified simulation before settlement) → re-open §5
  as a phase-2 differential-oracle project, sized then.

## 7. Application note: a credit tokenizer as first workload

*Question: credits issued against payment, transferred between agents,
burned on redemption for compute/services, with `outstanding ==
paid-in − redeemed` and no-double-redeem proven the way the AMM PoC's
theorems were. Does it fit?*

**(1) It fits the narrow phase-1 subset *better* than a general
program — it is close to the ideal workload.** A credit program is
accounting state transitions plus token ops: issue = SPL `MintTo`,
transfer = `TransferChecked`, redeem = `Burn` — all three are inside
`defaultCpiHandler`'s modelled set and inside `CPI.lean`'s builders;
payment-in in SOL or USDC is a System/SPL transfer — also modelled.
No oracles, no arbitrary CPI, no wide math (balances are u64 counters;
conservation is *linear* arithmetic — the easiest invariant class in
this proof style; cf. `vault_transfer_conserves_lamports`). No-double-
redeem is a state-flag + `require` pattern with a proof shaped exactly
like `counter_rejects_wrong_owner`. Against §5's missing-piece table,
a credit program needs *none* of the missing engine pieces to run on
real Solana/LiteSVM — it only needs the compiler.

**(2) As a lean-svm compile target: yes — the best fit of anything we
have.** lean-svm already ships ~80% of the pattern: `Examples.Vault`
(lamport conservation) and `Examples.BondingCurve` (buy/sell against a
reserve with `curve_buy_preserves_k`, `curve_sell_bounded_by_reserve`)
are a credit system in everything but naming. Our AMM PoC's theorem
*style* (full-generality statements, no positivity side-conditions
where avoidable) carries over; the statements themselves must be
re-made over `SvmState`, per §3.

**(3) Hard blockers — one real caveat, no showstoppers.**
- *Redemption semantics:* "burned on redemption **for
  compute/services**" — if redemption must CPI *into an arbitrary
  service program* atomically, that is outside the modelled CPI set
  (unknown programs error in the model, and the compiler's syscall
  surface is the invoke intrinsic — the *proofs* won't cover the
  callee). The clean phase-1 shape is: burn on-chain, service honours
  the burn off-chain (or the service program is itself one of ours,
  compiled the same way, with the composition proven at the tx level
  later). **(measured, from the CPI handler's coverage)**
- *Engine-side:* there is no Lean engine to run it in (§5) — it runs
  on LiteSVM/Agave like every other program. If the credit system was
  imagined as *executed by our Lean client*, that part waits on §5's
  phase-2 question; as an on-chain program proven in Lean, it does
  not.
- *Trust:* upstream's own not-audited disclaimer applies with full
  force to a value-bearing credit program; proofs cover the modelled
  semantics, and mainnet value needs independent audit on top.

*Effect on the recommendation:* it **strengthens** it — the credit
program replaces the AMM port as Spike S1's workload, because it is
simultaneously the dev's candidate first real product and the cheapest
possible test of Shape A. If S1 succeeds, the spike's output is not a
throwaway: it is v0 of the credit program.
