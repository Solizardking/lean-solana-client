import Poc.Amm

/-! Thin exe root for `poc-amm`: the AMM demo driver lives in
    `Poc.Amm.demoMain` so that importing `Poc.Amm` never collides with
    another module's root `main` (see `Poc.Swap`). -/

def main : IO Unit := Poc.Amm.demoMain
