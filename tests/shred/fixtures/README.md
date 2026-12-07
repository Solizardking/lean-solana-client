# Agave-produced shred fixtures

These 64 shreds are the independent-implementation anchor for the Lean shred
parser and verifier tests (`tests/shred/agave.lean`, driven by
`tests/run_shred.sh`). Every byte was produced and signed by Agave's own Rust
crates. Nothing here is hand-serialized, and the test pipeline only
transcribes the files (`scripts/shred_agave_bin.py`).

## Provenance

- **Target release: Agave v4.4.2** (tag `v4.4.2`, commit `1def29e`), the
  version mainnet runs.
- **Generator:** `scripts/shred_fixtures/` (Rust). It calls Agave's public
  shredder API, `solana_ledger::shred::Shredder::new(1000, 999, 0, 50093)`
  then `make_shreds_from_data_slice(&keypair, &data, true, chained root,
  0, 0, ..)`. Before writing anything it asserts, for every shred: Agave's
  own `Shred::verify(&leader)`, a `Shred::new_from_serialized_shred` round
  trip of the exact bytes, and an independent ed25519-dalek
  `verify_strict` of the signature over the Merkle root Agave reports
  (`Shred::merkle_root`).
- **Toolchain:** rustc **1.98.1**, the version Agave v4.4.2's
  `rust-toolchain.toml` pins.
- **Dependencies:** `solana-ledger` **=4.4.2** (feature
  `agave-unstable-api`). `scripts/shred_fixtures/Cargo.lock` started as a
  copy of Agave's own v4.4.2 workspace lock, and its `[patch.crates-io]`
  mirrors Agave's (Anza's rocksdb fork at `4dba80d` is needed for
  solana-ledger to compile; it plays no part in shredding). The resolved
  versions match Agave's lock, including `reed-solomon-erasure` 6.0.0,
  `solana-sha256-hasher` 3.1.0, `solana-signature` 3.5.2,
  `solana-keypair` 4.0.0, `solana-hash` 4.6.0, `curve25519-dalek` 4.1.3
  and `ed25519-dalek` 2.2.0.
- **Deterministic:** the inputs are fixed and ed25519 signing is
  deterministic, so regenerating reproduces these files byte for byte
  (checked on 2026-12-07; compare with `SHA256SUMS`).

## Fixed inputs (test-only, valueless)

Leader seed `0x55*32`, giving pubkey
`EMtq5F54UxgEwYx1bmZpRJXNodBPPqjFekwQZNjpzH3w`. That is the same key the
pure-Python ed25519 in `scripts/gen_shred_expected.py` derives from that
seed, so the two implementations agree. Slot 1000, parent 999, shred
version 50093, reference tick 0, chained Merkle root `0x77*32`, last batch
in the slot. Data: 3000 bytes, byte *i* = (*i* × 7) mod 251.

## What Agave produced

One FEC set (`fec_set_index` 0) with Merkle root
`2691da436001072daf6b5b881c33840044b424dddd2cdda2762cc60a0739a615`:

| Files | Variant | Contents |
| --- | --- | --- |
| `data_00`–`data_02` | `0xB6` (data, resigned, proof size 6) | size 987: 899 body bytes each |
| `data_03` | `0xB6` | size 391: the last 303 body bytes |
| `data_04`–`data_30` | `0xB6` | size 88: padding, no body |
| `data_31` | `0xB6` | size 88, flags `0xC0` (LAST_SHRED_IN_SLOT, which includes DATA_COMPLETE) |
| `code_00`–`code_31` | `0x76` (code, resigned, proof size 6) | 32 data / 32 coding shreds, position = index; Agave's Reed–Solomon parity |

Every shred carries the chained root `0x77*32` in the 32 bytes before its
proof, and an all-zero retransmitter signature in its last 64 bytes (no
retransmitter has re-signed it yet). Agave 4.4.2 always emits full 32:32
batches, padding the last one, so even 3000 bytes give proof size 6; and the
last batch in a slot is resigned, which cuts data capacity to 899 bytes per
shred.

## Files

- `data_NN.bin`, `code_NN.bin`: payloads exactly as `Shred::payload()`
  returned them (1203 and 1228 bytes).
- `leader.bin`: the 32-byte leader pubkey.
- `MANIFEST.txt`: one line per shred in Agave's output order: kind, index,
  `fec_set_index`, length, variant byte and Agave's `Shred::merkle_root`.
- `SHA256SUMS`: run `sha256sum -c SHA256SUMS` in this directory.

## Regeneration

```sh
cd scripts/shred_fixtures
cargo +1.98.1 run --release -- ../../tests/shred/fixtures
```

This needs a C++ compiler and libclang (rocksdb's build), plus network
access to crates.io and github.com for the patched git dependencies.
`tests/run_shred.sh` does **not** regenerate these files. It only pipes
them in, so the test suite runs without cargo.
