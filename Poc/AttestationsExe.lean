import Poc.Attestations

/-! Thin exe root for `poc-attestations`: the Attestations demo
    driver lives in `Poc.Attestations.demoMain` so that importing
    `Poc.Attestations` never collides with another module's root
    `main` (see `Poc.AmmExe`). -/

def main : IO Unit := Poc.Attestations.demoMain
