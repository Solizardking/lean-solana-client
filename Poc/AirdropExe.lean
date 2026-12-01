import Poc.Airdrop

/-! Thin exe root for `poc-airdrop`: the airdrop demo driver lives
    in `Poc.Airdrop.demoMain` so that importing `Poc.Airdrop`
    (e.g. `Poc.DarkPool`, for its SHA-256) never collides with
    another module's root `main` (see `Poc.AmmExe`). -/

def main (args : List String) : IO Unit := Poc.Airdrop.demoMain args
