# Refinement proofs with no proof by hand

`make autoproof` builds each program in `AUTO` (Makefile) with lean-svm, writes `Spec/Built/<name>.lean`
(scripts/spec-gen.mjs: the instruction words, decoded and checked by the kernel), then
`Spec/Auto/<name>.lean` (scripts/proof-gen.mjs: the theorem and the facts about this build the tactic needs),
and has Lean's kernel check

    theorem <name>_refines : Refines Built.<name> <Module>.entrypoint := by refine_auto …

`Refines` (Spec/Refine.lean) has no hypotheses beyond `Loaded` (constants at 0, the source's stack at the
build's first frame): on every input, whenever the build finishes, the source exits with the same code and leaves
every byte of the input region as the build did. Standard axioms only (propext, Classical.choice, Quot.sound).

## What the generator finds in the build

* lean-svm's account walk (`skipAccounts`, 13 instructions, any registers): a `SkipLoopAt` fact per loop.
* lean-svm's multiply-and-divide callee and its 64-step division loop (`SlowAt`, `DivLoopAt`, patterns read from
  Spec/MulDiv.lean).
* Every branch whose two paths meet again (a diamond, diamonds inside allowed): branch ↦ meeting point.

Each fact is checked by the kernel (`simp [SkipLoopAt]` over the per-instruction lemmas); the generator is not
trusted.

## What `refine_auto` does (Spec/Auto.lean, Spec/AutoMem.lean)

1. Steps the build symbolically from its entry (`halts_iff`), the registers kept as eleven values (`R`).
2. At an account walk: `skip_loop_set` (the cursor becomes a variable `w` with `skipV … = w`).
   At a call into mulDiv128Slow: `slow_call`, a case split on Kit's copy of the source's result.
   At a branch that meets again: `halts_join` (one run past it; a cursor `if dup then … else …` becomes a
   variable). Any other branch: split on the jump's condition.
3. At each exit: the source run on the same memory with the build's path facts — lazily (each definition unfolds
   by a propositional rewrite only where the run has got to), splitting a test of the source the facts do not
   settle; then the memories compared from the input region up (`Agree`: scratch below it dropped on either side,
   the same write peeled off both), contradictory paths closed by `omega`.

## Programs

| program | result | check time |
|---|---|---|
| lean-svm Noop | proven automatically | 1 s |
| lean-svm Counter | proven automatically | ~200 s |
| lean-svm HashCheck (sha256, clock syscalls, stack buffers) | proven automatically | ~30 s |
| RefProgs.CallTest (internal call, scratch at different stack addresses) | proven automatically | 1 s |
| RefProgs.MulDivTest (mulDiv128Slow call, 64-step division loop) | proven automatically | 2 s |
| lean-svm Vault | not yet: times out (below) | |
| CompilerRegression, Lending, DutchAuction, BondingCurve | not handled (below) | |

## Not handled

* **Vault**: three `pubkeyEq` checks compiled as early-exit chains whose paths meet again with the result in a
  register that holds a leftover value on one path. Joined, that register is an `if` the source's word-by-word
  tests cannot be read against cheaply; split instead, the paths multiply (~240 exits). Each exit is checked
  (most in 6–50 s) but the whole exceeds 45 minutes. Needs a summary for the compiled `pubkeyEq` (like
  `skip_loop_set`), turning the joined register into `if (pubkeyEq …) then 1 else 0`.
* **CompilerRegression**: the build loads instruction data after it has stored into the first account's data,
  which is the source's order only if the two do not overlap. That holds for every input the runtime lays out,
  but `Refines` quantifies over every memory: the statement needs a layout hypothesis (`RefinesOn`), which the
  generator does not yet write. Beyond that: 32-bit arithmetic (`alu32`, `sext32` against `UInt32` operations)
  and inline memset (8-byte stores against the source's byte loop), `sol_memcmp_` over stack buffers written in
  different widths.
* **CPI** (Lending, DutchAuction, BondingCurve: token transfers, PDA-signed): the build and the source build the
  instruction and account infos in different stack buffers; the AMM's hand proof needed `CpiSeesContents` as a
  hypothesis and a per-call refinement lemma (Spec/Amm). No automatic counterpart yet. They also use `zeroWords`
  (a loop with no summary yet) and `@[noinline]` handlers with many exits, which the stepper inlines.
