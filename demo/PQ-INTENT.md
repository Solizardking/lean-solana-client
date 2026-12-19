# Check a CLAWD PQ registry intent from lean-solana-client

Experimental, unaudited, read-only. The Python command reuses the client's
registry address and account-format helpers. It runs a separate Rust verifier
pinned to the public pQ-verifier commit. This is not a Lean proof, a native
EdgeNet TxV2 verifier, or a new on-chain instruction.

## 1. Look up a finalized registry record (Python only)

```sh
python3 demo/pq_verify_intent.py --lookup-only --authority "$AUTHORITY"
```

Use the public address of an already registered authority. On success,
`registry_record_checked` is true and `signature_valid` is null: no signature
was checked. The account is checked against the same pinned program and
RPC rules as the full verifier. An absent record is not a successful check.

## 2. Check an existing signed intent (Python and Rust)

Build the host adapter with Python 3 and Rust (tested with Rust 1.100.1):

```sh
cargo build --release --locked --manifest-path demo/pq-intent-host/Cargo.toml
python3 demo/pq_verify_intent.py \
  --authority "$AUTHORITY" --verifier "$VERIFIER" \
  --action-digest "$ACTION_DIGEST_HEX" --expected-nonce "$NEXT_NONCE" \
  --envelope intent.json
```

The JSON envelope has exactly five fields: integer `nonce` and
`expires_slot` (unsigned 64-bit), `key_hex` (1312-byte ML-DSA-44 public
key), `signature_hex` (2420-byte detached signature), and `proof_hex`
(the registry's encoded InclusionProof). See the pinned
[pQ-verifier protocol](https://github.com/Solizardking/pQ-verifier/tree/fb002d60e4d0800d26c03e93a635352f0e26c5c0)
for signing bytes and context. The expected authority, verifier address,
action digest, and nonce must come from the caller's trusted configuration
or application state, not the envelope.

The command pins Solana mainnet's genesis and the CLAWD PQ Registry
program `4Qsunqiug2kSojoMWPPtnfShe7U3M3KiWmnBWPBrDkig`. It derives
the authority's PDA, checks finalized record ownership and format, and
verifies against that snapshot. Set `PQ_RPC_MAINNET` to override the
default public RPC. Full verification reports both `registry_record_checked: true` and
`signature_valid: true` only after both checks pass. The result trusts that RPC, is not an inclusion proof
for chain state, and may become stale after a rotation. It does not consume
a nonce: a repeated CLI check with the same expected nonce can pass again.
It will not sign, send transactions, change the registry, or execute the
action. Do not use it as production authorization.

## Offline integration tests

```sh
cargo build --release --locked --bins --examples --manifest-path demo/pq-intent-host/Cargo.toml
python3 -m unittest discover -s demo -p test_pq_verify_intent.py -v
```

The lookup tests also run without Rust:

```sh
python3 -m unittest discover -s demo -p test_pq_intent_lookup.py -v
```

The fixture uses a public, deterministic seed and entirely synthetic account
data. Do not fund or register the test key.
