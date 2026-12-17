import Poc.DarkPool

/-! Thin exe root for `poc-darkpool`: the Dark Pool demo driver
    lives in `Poc.DarkPool.demoMain` so that importing
    `Poc.DarkPool` never collides with another module's root
    `main` (see `Poc.AmmExe`). -/

def main : IO Unit := Poc.DarkPool.demoMain
