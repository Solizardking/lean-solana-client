# SolanaOS Kit (`sos`)

Write Solana programs in Lean, prove what they do, prove the compiled program does it too, and now prove what the
programs they call do. SolanaOS Lean's level-up of [lean-solana-kit](https://github.com/MidTermDev/lean-solana-kit)
(v0.1.0, Apache-2.0, MidTermDev; see [NOTICE](NOTICE), [MODIFICATIONS.md](MODIFICATIONS.md)).

```sh
sos new hello vault && cd hello   # or: sos new hello (the counter)
sos build      # Lean's kernel checks every proof; lean-svm compiles to sBPF
sos test       # LiteSVM against the real SPL Token, Memo and System programs
sos prove      # axioms of every theorem; the compiled bytes proven against the source; build/prove/status.json
sos hash-check dump.so   # the program on chain is the proved build
```

What SolanaOS Kit adds (details: [docs/sos.md](docs/sos.md); every assumption: [ASSUMPTIONS.md](ASSUMPTIONS.md)):

* a Lean model of the programs a Solana program calls (System, SPL Token, Token-2022, SPL Memo, Agave's signer rule),
  with every CPI hypothesis lean-solana-kit and lean-amm assume **proven** of it;
* a proof that the kit's `CpiSeesContents` cannot hold of lean-svm's own handler, and a replacement that does hold;
* System transfer and SPL Memo building blocks, proven byte by byte;
* a token-vault template (deposit, PDA-signed withdraw, memo, lamport payment) proven end to end with nothing
  assumed about the programs it calls, and tested in LiteSVM against the real ones;
* no `sorry`, no `ofReduceBool`: every theorem rests on `propext`, `Classical.choice`, `Quot.sound` only.

Not yet: bytecode-level proofs of programs that make CPIs (`sos prove` says NOT PROVEN for them; ASSUMPTIONS.md G1).

---

The upstream README follows (`lsk` is now `sos`; `lsk` remains as an alias).

# Lean Solana Kit

Write Solana programs in Lean, prove what they do, and prove the compiled program does it too.

```sh
lsk new hello && cd hello
lsk build      # Lean's kernel checks every proof; lean-svm compiles to sBPF
lsk test       # runs the program in LiteSVM, Agave's runtime
lsk prove      # what each theorem rests on; then the compiled bytes proven against the Lean source
lsk deploy     # prints the deploy commands for a fresh wallet (runs nothing)
lsk verify ID  # prints the steps for Solscan's verified mark (runs nothing)
```

**[Getting started](docs/getting-started.md)**: from nothing to a proven, deployed, verified program.

## What's in it

* **Kit** ([reference](docs/kit.md)): building blocks for programs (signer, writable, owner and key checks;
  overflow-checked math; lamport moves; 128-bit multiply-and-divide; PDAs; token and system calls), each an ordinary
  `SolanaM` definition plus a theorem saying exactly what it does.
* **`lsk`** (`bin/lsk`): one command from a new project to a verified deployment.
* **A template** (`templates/program`): a counter built from Kit, its proof, and a LiteSVM test.
* **The prover** (`Spec/`): sBPF v3 as a Lean definition, what "a build refines its source" means, and
  `refine_auto`, a tactic that proves it for a build with no proof written by hand.

Every theorem rests on Lean's three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## What `lsk prove` proves

For a program within the prover's reach, `Refines Built.hello Program.entrypoint`: on every input on which the
compiled program finishes, the Lean source exits with the same code and leaves the same bytes in the accounts. So
what you proved of the source holds of the bytes you deploy.

Today the prover handles account checks, arithmetic, account data reads and writes, lean-svm's account walk and its
multiply-and-divide. It does not yet handle calls to other programs (token transfers, PDA signing) or most loops;
for those, `lsk prove` says `bytecode: NOT PROVEN` and the program is tested, not proven. What it covers and why is
in [`Spec/AUTO.md`](Spec/AUTO.md). Theorems are about runs that finish: the compute meter and memory faults are
outside the model.

## Built with it

[Lean AMM](https://github.com/MidTermDev/lean-amm), live on Solana mainnet: every instruction proven at the
bytecode level against its Lean source, and verified on Solscan.

## Requirements

[elan](https://github.com/leanprover/elan) (Lean 4.36, fetched on first build), git, a POSIX shell; Node.js 18+ for
`lsk prove`; Rust for `lsk test`; Solana CLI 4.x to deploy. Programs compile with
[lean-svm](https://github.com/aeyakovenko/lean-svm).

Apache-2.0 (`LICENSE`, `NOTICE`).
