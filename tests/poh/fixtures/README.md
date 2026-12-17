# Agave-produced slot fixture (entries + shreds)

One slot of real Solana entries, built, PoH-hashed, serialized and shredded
by Agave v4.4.2's own crates. It anchors `tests/poh/poh.lean`, which
`tests/run_poh.sh` runs. The test pipeline only transcribes these files
(`scripts/poh_bin.py`), so every check on the Lean side is against Agave.

## Provenance

- **Target release: Agave v4.4.2** (tag `v4.4.2`, commit `1def29e`), the
  same pin as `tests/shred/fixtures/`.
- **Generator:** `scripts/shred_fixtures/src/bin/poh_fixtures.rs`, in the
  same Cargo project (same `Cargo.lock`, which only gained the entry and
  transaction crates below). It uses `solana-entry` **=4.4.2**
  (`next_versioned_entry`, `Entry::verify`), `solana-transaction` 5,
  `solana-system-transaction` 5 and `solana-message` 5 to build and sign
  the transactions, `wincode` 0.6 to serialize `Vec<Entry>` as Agave does,
  and `Shredder::make_merkle_shreds_from_entries` from `solana-ledger`
  **=4.4.2** to shred it.
- **Asserted before anything is written:** every entry verifies against
  the previous hash (`Entry::verify`); every transaction verifies
  (`VersionedTransaction::verify_and_hash_message`); every shred passes
  `Shred::verify(leader)`; and `Shredder::deshred` of the data shreds
  gives back exactly the wincode bytes in `entries.bin`, which deserialize
  to the same entries.
- **Toolchain:** rustc **1.98.1** (Agave v4.4.2's pin).
- **Deterministic:** fixed inputs and deterministic ed25519 signing;
  regenerating reproduced these files byte for byte (checked on
  2026-12-17; compare with `SHA256SUMS`).

## Fixed inputs (test-only, valueless)

Leader secret `0x55*32` (the same leader as `tests/shred/fixtures/`), slot
1001 (parent 1000), shred version 50093, chained Merkle root seed
`0x77*32`, start hash `0x42*32` (also the transactions' recent blockhash).
Payers `[0x10+i; 32]`, recipients `[0xA0+i; 32]`, lookup table key
`0xEE*32`.

64 ticks of 12,500 hashes each. Before tick *t* come *t* mod 4 transaction
entries, each holding 1 + (*t*+*k*) mod 3 system transfers and 100 + 7*t*
hashes; the tick takes the rest. Transfer *n* is, by *n* mod 3, a legacy
single-signer transfer, a legacy two-signer transfer, or a v0 transfer
whose recipient comes from the lookup table.

## What Agave produced

`SUMMARY.txt`: 160 entries (64 ticks), 192 transactions, 256 signatures,
800,000 hashes, 56,520 bytes of wincode `Vec<Entry>`, last hash
`837ce838…5923b2`.

| Files | Variant | Contents |
| --- | --- | --- |
| `data_000`–`data_031` | `0x96` (data, chained, proof size 6) | FEC set 0, size 1051 each (963 body bytes), Merkle root `cfdde55c…bd8a99` |
| `code_000`–`code_031` | `0x66` (code, chained, proof size 6) | FEC set 0 parity |
| `data_032`–`data_063` | `0xB6` (data, chained, resigned) | FEC set 32, Merkle root `9a26d641…408605`; `data_063` has flags `0xC0` (LAST_SHRED_IN_SLOT) |
| `code_032`–`code_063` | `0x76` (code, chained, resigned) | FEC set 32 parity |

Set 0 chains to the seed `0x77*32`; set 32 chains to set 0's root. The two
sets have different layouts (not resigned: erasure shards of 987 bytes;
resigned: 923 bytes), so recovery is tested on both.

## Files

- `data_NNN.bin`, `code_NNN.bin`: payloads as `Shred::payload()` returned
  them (1203 and 1228 bytes).
- `entries.bin`: `wincode::serialize(&Vec<Entry>)`, the bytes deshred must
  produce.
- `leader.bin`: the leader pubkey.
- `MANIFEST.txt`: per shred, kind, index, `fec_set_index`, length and
  Agave's `Shred::merkle_root`.
- `SUMMARY.txt`: start and last hash, counts, chained root seed.
- `SHA256SUMS`: `tests/run_poh.sh` checks it before running.

## Regeneration

```sh
cd scripts/shred_fixtures
cargo +1.98.1 run --release --bin poh_fixtures -- ../../tests/poh/fixtures
```

Needs a C++ compiler and libclang (rocksdb's build) and network access to
crates.io and github.com. `tests/run_poh.sh` never regenerates.
