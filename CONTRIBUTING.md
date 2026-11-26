# Contributing

Thanks for looking. A few rules keep the project honest about its thesis:

1. **Pure Lean + compiler intrinsics.** No C stubs, no hand-written `.s` files, no `lean -c`/gcc in the output path. Syscalls, atomics, fences, futex and SIMD are intrinsics in `rt/Intrinsics.lean`, lowered by `Lsc/Codegen.lean`. gcc may only build throwaway comparison baselines under `evidence/`.
2. **Effects are token-threaded.** Every effectful intrinsic takes and returns a `UInt64` token. `lsc build` runs the effect checker and refuses programs where an effect could be dropped or reordered. Don't bypass it (`build-unchecked` exists only for the negative test).
3. **Real numbers only.** Benchmarks go in the phase docs with ranges over repeated runs, and the raw output goes in `evidence/`.
4. **Tests must pass in all modes:** `./tests/run_effects.sh && ./tests/run_closures.sh && ./tests/run_arrays.sh && ./tests/run_sha.sh && ./tests/run_ed25519.sh`. Each runner builds in the default, `--no-ra` and `--no-inline` modes where that applies.
5. Keep commits small, one step per commit, with a message that says what changed and why.

Toolchain: Lean `v4.36.0` via elan (`lean-toolchain`), `lake build`, Linux x86-64.
