# Curve v2 launch verification: mainnet fixture

Offline reproduction for the finalized $TEST launch at Solana mainnet slot
480069544, outer instruction 8. Solana public RPC and PublicNode returned matching
base64 transaction bytes and transaction execution metadata with finalized
commitment. The two saved JSON files are public RPC responses, not a finality proof.
The token is classic SPL (not custom p-token) and its address does not end in LEAN.
Do not apply a future site vanity policy to historical or off-site launches.

With Python 3.10+ and Lean 4.36.0 on PATH:

    python3 test_fixture.py
    lean-prover verify "$(pwd)/LaunchWitness.lean" --json prover-verdict.json

The test regenerates the witness, runs the Lean checker on it, and expects
six independently modified witnesses to be rejected. The checked statement is
LaunchWitness.check_sound: acceptance implies the exact conjunction Rules.
Only the standard axioms were reported. No model-generated proof or remote
prover job is involved. The local Clawd prover CLI at
f610b6d9b5fff2413b71731b53cfb358d6fa6d7a audited the Lean file using Lean 4.36.0.

Scope: this is a witness checker for the browser path with a fresh signed custody
account, one top-level CreateCurve, and no address table lookups. Python decodes
the raw receipt, checks the canonical custody PDA and feeds public chain metadata
to Lean. The decoder and PDA code are not proved by check_sound. RPC execution,
signatures and finality are not independently replayed or cryptographically
established by this fixture. The receipt does not bind the historical executable
hash and does not prove contract correctness, token safety, general launch
coverage, or website attribution. Do not use it as a production badge yet.

Next: versioned historical deployment manifests, a general raw transaction adapter
with address-table/ATA support, and backfill coverage checks before exposing any
public verification badge. Never infer a historical executable from the current
ProgramData account alone.
