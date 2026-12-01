import Poc.PToken

/-! Thin exe root for `poc-ptoken`: the p-token demo driver
    lives in `Poc.PToken.demoMain` so that importing `Poc.PToken`
    never collides with another module's root `main` (see
    `Poc.AmmExe`). -/

def main : IO Unit := Poc.PToken.demoMain
