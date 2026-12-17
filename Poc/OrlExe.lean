import Poc.Orl

/-! Thin exe root for `poc-orl`: the ORL demo driver lives in
    `Poc.Orl.demoMain` so that importing `Poc.Orl` never collides
    with another module's root `main` (see `Poc.AmmExe`). -/

def main (args : List String) : IO Unit := Poc.Orl.demoMain args
