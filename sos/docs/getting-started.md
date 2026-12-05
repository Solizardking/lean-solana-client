# Getting started: a proven Solana program in Lean

This guide goes from nothing to a program that is written in Lean, proven, tested in Agave's runtime, deployed and
verified on Solscan. It takes one command per step: `bin/lsk` from [lean-solana-kit](https://github.com/MidTermDev/lean-solana-kit).

| step | command | what it does |
|---|---|---|
| 1 | `lsk new hello` | a project: a counter program built from Kit, its proof, a LiteSVM test |
| 2 | `lsk build` | Lean's kernel checks every proof (`lake build`), lean-svm compiles the program to `build/hello.so` |
| 3 | `lsk test` | runs `build/hello.so` in LiteSVM, Agave's runtime |
| 4 | `lsk prove` | lists what each theorem rests on; then proves the compiled bytes refine the Lean source |
| 5 | `lsk deploy` | prints the commands that deploy it from a fresh wallet; runs nothing |
| 6 | `lsk verify <PROGRAM>` | prints the commands that give it Solscan's verified mark; runs nothing |

## What you need

* [elan](https://github.com/leanprover/elan) (Lean's installer). The project's `lean-toolchain` asks for Lean
  4.36.0 and elan fetches it on the first build.
* git, and a POSIX shell.
* For `lsk test`: Rust (`cargo`). The first run compiles LiteSVM, a few minutes.
* For `lsk prove`: Node.js 18 or later.
* For deploying: the [Solana CLI](https://docs.anza.xyz/cli/install) 4.x (3.x does not know sBPF v3, the
  format lean-svm compiles to and mainnet runs).
* For verifying: Docker and the [solana-verify CLI](https://github.com/Ellipsis-Labs/solana-verifiable-build).

Get `lsk`:

```sh
git clone https://github.com/MidTermDev/lean-solana-kit
export PATH="$PWD/lean-solana-kit/bin:$PATH"
```

## 1. A new project

```sh
lsk new hello && cd hello
```

```
hello/
  lakefile.toml     requires lean-solana-kit at a tagged version (Kit, and the prover for lsk prove)
  lean-toolchain    Lean 4.36.0
  Program.lean      the program and its proof
  tests/            the LiteSVM test (Rust)
```

`Program.lean` is a counter. Account 0 holds an 8-byte count and belongs to the program; account 1 must sign; the
instruction is an amount to add. It is written with Kit's blocks:

```lean
@[inline] def add (counter user : AccountView) (progId : Ptr) (amt : UInt64) : SolanaM Unit := do
  requireSigner user
  requireWritable counter
  requireOwner counter progId Err.illegalOwner
  let len ← AccountView.dataLen counter
  SolanaM.require (len == 8) Err.invalidAccountData
  let n ← AccountView.readDataU64 counter 0
  let m ← checkedAdd64 n amt
  AccountView.writeDataU64 counter 0 m
```

and its theorem `add_ok` says what a successful run did: the user signed, the counter is the program's, the count
grew by exactly `amt` with no wrap-around, and no other byte of memory changed. The proof is ten lines because each
Kit block comes with its own theorem ([Kit reference](kit.md)).

lean-svm compiles a restricted subset of Lean: `SolanaM` do-blocks of `@[inline]` helpers over raw memory, no
heap. Write new code in the style of `Program.lean` and the reference programs in [lean-amm's `RefProgs/`](https://github.com/MidTermDev/lean-amm/tree/main/RefProgs).

## 2. Build

```sh
lsk build
```

```
✔ [66/68] Built Program
build/hello.so: 1232 bytes, sha256 c2ebdcef…
```

The first build fetches Kit and lean-svm and builds them (about a minute on four cores). Every theorem is checked
on every build: a proof that no longer holds stops the build, so there is never a `.so` whose proofs failed. (A
`sorry` is only a warning to Lean; `lsk prove` refuses it.)

## 3. Test

```sh
lsk test
```

```
ok   adds 7
ok   refused without the user's signature
ok   refused on overflow
ok   adds up to the maximum
```

Proofs are about the Lean source under lean-svm's model of the machine; the test runs the compiled program in
Agave's own runtime. Keep both.

## 4. Prove

```sh
lsk prove
```

Two parts.

**The source.** For every `theorem` in `Program.lean` (in namespace `Program`), `lsk` prints what it rests on and
fails if anything but Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) appears, so a
`sorry` or a new axiom cannot pass.

**The bytes.** `build/hello.so` is turned into a Lean definition (`Proof/Built/hello.lean`, each instruction word
decoded and checked by the kernel) and a theorem is written for it (`Proof/hello.lean`):

```lean
theorem hello_refines : Refines Built.hello Program.entrypoint := by
  refine_auto hello Program [hello_loop_24] [5 => 14, 15 => 23, …]
```

`Refines` ([`Spec/Refine.lean`](../Spec/Refine.lean)): on every input on which the compiled program finishes, the
Lean source exits with the same code and leaves the same bytes in the input region (accounts and instruction data).
So whatever you proved of the source holds of the bytes you deploy. `refine_auto` writes the proof by stepping
through the compiled code symbolically against sBPF v3's semantics ([`Spec/Sbpf.lean`](../Spec/Sbpf.lean)).

What to expect today:

* The prover covers account checks, arithmetic, reads and writes of account data, lean-svm's account walk and its
  multiply-and-divide. It unfolds only the definitions it lists (`libDefs` in `Spec/Auto.lean`: lean-svm's
  library and Kit's checks) and the program's own. The template is proven. It does not yet cover cross-program calls (token transfers,
  PDA signing), loops other than those two, or internal calls with many exits. For those it fails, says
  `bytecode: NOT PROVEN`, points to [`Spec/AUTO.md`](../Spec/AUTO.md), and exits with status 1. The source theorems
  still hold; the bytes are then tested, not proven. Lean AMM's bytecode was proven by hand
  ([lean-amm's `Spec/Amm/`](https://github.com/MidTermDev/lean-amm/tree/main/Spec/Amm)).
* The theorem is about runs that finish: the compute meter and memory faults are outside the model.

## 5. Deploy

```sh
lsk deploy            # or: lsk deploy mainnet-beta
```

`lsk` deploys nothing and never touches a key. It prints the commands, for you to run yourself:

```sh
solana-keygen new -o keys/deployer.json    # a fresh wallet, for this program only; fund it
solana-keygen new -o keys/program.json     # the program's address
solana rent 1232
solana program deploy build/hello.so --program-id keys/program.json \
  --keypair keys/deployer.json --upgrade-authority keys/deployer.json -u devnet
```

Use a wallet made for this program, not one you use for anything else: it becomes the upgrade authority. `keys/` is
in the project's `.gitignore`; keep it out of any repository. Deploy to devnet first.

## 6. Verify

```sh
lsk verify <PROGRAM>
```

prints the [Lean Verify](https://leanclient.app/verify) steps. Lean Verify is a Docker image
(`ghcr.io/midtermdev/lean-verify:4.36.0`, from [lean-Solana-client's
`verify/`](https://github.com/MidTermDev/lean-Solana-client/tree/main/verify)) in which OtterSec's `solana-verify`
rebuilds a Lean program from its public repository and compares it with the bytes on chain:

```sh
alias lean-verify='docker run --rm -u "$(id -u):$(id -g)" -v "$PWD:/build" ghcr.io/midtermdev/lean-verify:4.36.0'
lean-verify init hello 'lake build && lake exe lean-svm build Program Program.entrypoint -o "$OUT"'
lean-verify check <PROGRAM>       # when the chain matches, prints the two solana-verify commands to publish it
git add verify && git commit -m "Lean Verify" && git push
lean-verify status <PROGRAM>
```

The verifier's build runs `lake build`, so it checks the proofs too. The mark says the bytes on chain are what the
repository builds; the proofs say what that build does. Neither is an audit.

## Versions

lean-solana-kit is versioned by git tags `vX.Y.Z`; `lsk new` writes the tag into `lakefile.toml`. To use
another copy or revision (a fork, a branch, a local clone): `LSK_GIT=<url or path> LSK_REV=<tag, branch or
commit> lsk new hello`, or edit `lakefile.toml` and run `lake update`.
