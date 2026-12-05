import Lake
open Lake DSL

package lsc

lean_lib Lsc

@[default_target]
lean_exe lsc where
  root := `Main
  supportInterpreter := true

/-! PoC apps (branch `poc-apps`): five proof-of-concept Solana applications
    in standard Lean 4, built on this client's own stack and conventions.
    See poc/README.md. Each app is one module with its own `main`. -/

lean_lib Poc

/-! Metaplex Core / Agent Registry slice, proof certificates, and the
    Winternitz post-quantum agent spec. `lake build Metaplex` builds every
    module under `Metaplex/` (there is no `Metaplex.lean` root). -/

lean_lib Metaplex where
  globs := #[.submodules `Metaplex]

lean_exe «poc-perps» where
  root := `Poc.Perps
  supportInterpreter := true

lean_exe «poc-x402» where
  root := `Poc.X402
  supportInterpreter := true

lean_exe «poc-airdrop» where
  root := `Poc.Airdrop
  supportInterpreter := true

lean_exe «poc-amm» where
  root := `Poc.AmmExe
  supportInterpreter := true

lean_exe «poc-swap» where
  root := `Poc.Swap
  supportInterpreter := true
