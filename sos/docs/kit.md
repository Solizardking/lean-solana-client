# Kit

Proven building blocks for Solana programs written in Lean and compiled to sBPF by
[lean-svm](https://github.com/aeyakovenko/lean-svm). Each block is an ordinary `SolanaM` definition, so it
compiles with the rest of the program, plus a theorem saying exactly what it does. Every theorem rests on Lean's
three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Use it

In a project's `lakefile.toml`:

```toml
[[require]]
name = "lean-solana-kit"
git = "https://github.com/MidTermDev/lean-solana-kit"
rev = "v0.1.0"
```

then `import Kit` (it brings lean-svm, rev `0b534f9`, and its `lean-svm build` compiler) and use Lean 4.36
(`lean-toolchain`). Tags `vX.Y.Z` name the versions. Lake builds only what a project imports, so `import Kit` builds
Kit, not `Spec/`. `bin/lsk new <name>` makes a project that already requires it
([getting started](getting-started.md)).

```
lake build Kit                       # check every proof
```

lean-svm compiles a restricted subset of Lean: write programs as `SolanaM` do-blocks of `@[inline]` helpers, as
the reference programs do.

## Writing a proof with Kit

A program is a chain of `SolanaM` steps; a theorem says what holds when the chain succeeded
(`prog s = .ok u s'`). Peel one step at a time: `bind_ok` splits off the first step, the block's `_ok` theorem
says what that step proved and that it changed nothing, and `rw` carries on in the same state:

```lean
theorem add_ok … (h : add counter user progId amt s = .ok u s') : … := by
  unfold add at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h                                   -- a read: the value is `s.readU64 p`
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨m, s1, h1, h⟩ := bind_ok h; obtain ⟨hm, _, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  …
```

Give each step's facts their own names (`subst` reorders hypotheses, and a reused `h` comes back as the wrong
one). The full example is `templates/program/Program.lean`; larger ones are in [lean-amm's `RefProgs/`](https://github.com/MidTermDev/lean-amm/tree/main/RefProgs). Never let `simp`
unfold `SolanaM.bind` itself: use `bind_ok`, `bind_apply` and the `_eq`/`_ok` theorems.

## Blocks

`s` is the machine state before a step, `s'` after. "Changes nothing" means `s' = s`.

| Block | File | Guarantee |
|---|---|---|
| `requireSigner acc` | Checks | succeeds exactly when the account's signer flag is set; changes nothing (`requireSigner_eq`) |
| `requireWritable acc` | Checks | succeeds exactly when the writable flag is set; changes nothing |
| `requireKey acc k` | Checks | succeeds exactly when the account's key equals the 32 bytes at `k`; changes nothing |
| `requireOwner acc k` | Checks | succeeds exactly when the account's owner equals the key at `k`; changes nothing |
| `requireDistinct a b` | Checks | succeeds exactly when the two keys differ; changes nothing |
| `checkedAdd64`, `checkedSub64`, `checkedMul64` | Math | succeed exactly when the true result fits in 64 bits, and return it; change nothing |
| `mulDiv64_ok`, `mulDiv64Ceil_ok` | Math | lean-svm's 128-bit multiply-and-divide returns ⌊a·b/d⌋ (⌈a·b/d⌉), writing only 8 bytes below the stack pointer |
| `moveLamports src dst amt` | Lamports | takes exactly `amt` from `src`, gives it to `dst`, total unchanged, no other byte written; a failure names its cause and changes nothing |
| `copyKey dst src` | Keys | the key at `dst` becomes the key at `src`; no byte outside the 32 written changes |
| `createProgramAddress` | Pda | Solana's `create_program_address` (SHA-256, off-curve test), checked against the CLI |
| `sysInvokeSignedC_signer_derived` | Pda | under `AgaveSigners`, a successful call's signer the caller does not hold is derived from the seeds passed |
| `authority_signed_by_seeds` | Pda | the same, for an authority that did not sign the transaction |
| `tokenTransferChecked_ok` | TokenCall | under `TransferCheckedSpecFor P`, lean-svm's call moves exactly the amount between the two balances and checks mint, owner, decimals; nothing else changes but 376 bytes of stack |
| `tokenTransferCheckedSigned_ok` | TokenCall | the same with PDA seeds (448 bytes of stack); under `AgaveSigners`, the authority is the seeds' address unless it signed |
| `transferTokens`, `transferTokensSigned` | TokenCall | the two calls, first checking the program is SPL Token |
| `tokenMintToSigned_ok`, `tokenBurn_ok` | TokenMint | under `MintToSpec` / `BurnSpec`, supply and balance move by exactly the amount; mint authority (or owner) checked; signed mint only through the seeds |
| `systemAllocateSigned_ok` | System | under `AllocateZeroSpec`, a zero-byte allocation writes only its stack; under `AgaveSigners`, it proves the account is the seeds' address |

Supporting lemmas: `Step` (stepping through `SolanaM`, `Atomic`/`ReadOnly`: a sequence of checks ending in an
atomic step does all its writes or none), `Mem` (word reads and writes, kernel-checked), `MulDiv` (lean-svm's
multiply-and-divide re-proven without `bv_decide`).

## Hypotheses

The blocks that call other programs need assumptions about them, because lean-svm hands calls to a handler
(`SvmState.cpiHandler`) about which nothing is known. They are stated as properties of that handler:

| Hypothesis | Models |
|---|---|
| `TransferCheckedSpecFor P h K` | the token program with id `K`: a successful `TransferChecked` of a mint satisfying `P` checked mint, owner, decimals, balance, and moved exactly the amount (`TransferCheckedSpec` = every mint) |
| `MintToSpec`, `BurnSpec` | the token program's `MintTo` and `Burn`: authority checked, supply and balance moved by exactly the amount |
| `AllocateZeroSpec` | the System program: a zero-byte `Allocate` changes nothing but its own account record |
| `AgaveSigners h cs id` | Agave's runtime: a call succeeds only if every account it asks to sign is a signer of the caller (`cs`) or derived from the seeds passed with program id `id` |

They describe what Agave and the real programs do; lean-amm's `RefineRuntime.handler` implements the same rules
executably and agreed with Agave on its refinement cases. They are assumptions, not theorems about those programs.

The call blocks also assume where the loader put things, as hypotheses of each theorem:

* `AboveStack sp a`: the account lies above the stack pointer with 16 MiB before the end of memory;
* `Apart p q`: the two 8-byte balances do not overlap (distinct keys are not enough: keys are data);
* the stack has the bytes the call uses; token account data within Solana's 10 MiB.

## Examples

* `templates/program/Program.lean`: the counter `bin/lsk new` starts from; its proof is ten lines of Kit's theorems.
* [`RefProgs/Vault.lean`](https://github.com/MidTermDev/lean-amm/blob/main/RefProgs/Vault.lean) (lean-amm): lamport vault; only the stored owner withdraws, lamports conserved, nothing else changes.
* [`RefProgs/Escrow.lean`](https://github.com/MidTermDev/lean-amm/blob/main/RefProgs/Escrow.lean) (lean-amm): lamport escrow; funds go to the taker with the maker's signature or back with the taker's.
* [`RefProgs/TokenVault.lean`](https://github.com/MidTermDev/lean-amm/blob/main/RefProgs/TokenVault.lean) (lean-amm): SPL token vault held by a PDA; only the stored owner withdraws; the PDA signs only
  through the program's seeds.
* [`AmmProofs/`](https://github.com/MidTermDev/lean-amm/tree/main/AmmProofs) (lean-amm): the live Lean AMM, every instruction; `AmmProofs/Summary.lean` states all of it.
* `tests/refprogs`: runs the three reference programs in LiteSVM against the real SPL Token program
  (`cargo run --release --manifest-path tests/refprogs/Cargo.toml`, after building the `.so` files into `build/`).
