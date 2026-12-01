import Poc.Rwa

/-! Thin exe root for `poc-rwa`: the RWA demo driver lives in
    `Poc.Rwa.demoMain` so that importing `Poc.Rwa` never collides
    with another module's root `main` (see `Poc.AmmExe`). -/

def main : IO Unit := Poc.Rwa.demoMain
