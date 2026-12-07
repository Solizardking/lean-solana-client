# On-chain program attestation

`scripts/attest_programs.py` answers one question from chain state: **is the
program deployed at this address the build a proof (or audit) is about, and
can anyone still change it?** It is read-only (`getSlot` and `getAccountInfo`
only; nothing is signed or sent) and uses the Python standard library.

```sh
python3 scripts/attest_programs.py --selftest                     # offline parser checks
python3 scripts/attest_programs.py attest/percolator-mainnet.json  # human-readable
python3 scripts/attest_programs.py attest/percolator-mainnet.json --json > evidence/attest/....json
```

For each program it checks the BPF Upgradeable Loader layout directly (base64
account data, not the RPC's `jsonParsed`): the program account (tag 2) names
its ProgramData account (tag 3: last-deploy slot, `Option<Pubkey>` upgrade
authority, then the ELF). The ELF is hashed two ways because ProgramData is
zero-padded: by the ELF header's own length (end of the section header
table) and with trailing zeros stripped (solana-verify's convention). A pin
matches if either equals it. Exit 0 = every program matches and, if the pin
file sets `expect_frozen`, has no upgrade authority; 1 = mismatch; 2 = error.

## Pin files

| File | What it pins | Source |
|---|---|---|
| `percolator-mainnet.json` | the four mainnet programs and `V2_*_ELF_SHA256` hashes that percolator-lean's Mainnet/W4 theorems (`mainnetAllProgramsFrozen`) assume | `Percolator/Verify/MainnetFacts.lean` at aeyakovenko/percolator-lean `dcf6996` |

## Result on record: percolator mainnet, 2026-12-07

`evidence/attest/percolator-mainnet-2026-12-07.json` (finalized slot
478488890). **All four programs FAIL both conditions:**

| Program | Chain ELF sha256 (header length) | Bytes | Pinned | Last deploy slot | Upgrade authority |
|---|---|---|---|---|---|
| percolator.so | `0cd5124bcb5a9e1a…` | 106,544 | `395fdd2fce72761e…` | 476408265 | `A3Mu2n…` live |
| oracle_adapter.so | `819948679688d31f…` | 18,616 | `aa40b29e832eca74…` | 476408292 | `A3Mu2n…` live |
| oracle_amm_matcher.so | `a1e48a5bdc92563d…` | 23,608 | `943a6756eb1386f7…` | 476695324 | `A3Mu2n…` live |
| reward_module.so | `2f184aec8fad5418…` | 21,856 | `7f067ab8dfc04e8c…` | 476408318 | `A3Mu2n…` live |

The zero-trimmed hashes differ from the pins too (each ELF ends in 15 zero
bytes), so the mismatch is not a hashing-convention artefact.

This independently reproduces the findings of percolator-lean issue #21 and
PR #22. The maintainer closed both on 2026-12-07 as out of scope for the
proof claims (issue: "the upgrade authority is retained and disclosed"; PR:
"the upgrade authority is retained and documented"). `MainnetFacts.lean`
itself states that W4 holds only *once* the authority is burned, so the
theorems are conditional and the chain does not currently meet the
condition. Those theorems describe the pinned builds, not the code now
deployed.

What this does **not** establish: which source tree the deployed bytes were
built from, or whether that code is safe. Reproducing the deployed hashes
from a tagged commit is the follow-up that would.
