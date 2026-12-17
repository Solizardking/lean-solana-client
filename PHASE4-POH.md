# Phase 4 (replay, slice 1): from shreds to verified Proof of History, in Lean

This slice takes one slot as a validator receives it, as Merkle shreds, and
checks it in Lean up to the point where execution would start. Every byte
of the input was made by Agave v4.4.2's own crates
(`tests/poh/fixtures/README.md`), so each check is against Agave:

1. **Shreds** (`prog/shred/shred.lean`): all 128 shreds parse, prove into
   their FEC set's Merkle root and carry the leader's signature over it.
2. **Chaining**: each shred's chained Merkle root is the seed for set 0 and
   the previous set's root for set 32.
3. **Recovery** (`prog/shred/fec.lean`): Reed–Solomon over GF(2^8)
   rebuilds dropped data shreds from coding shreds, for both layouts in
   the slot (set 0 not resigned with 987-byte shards; set 32 resigned with
   923-byte shards).
4. **Deshred** (`SolEntry.deshred`): `Shredder::deshred`'s rules
   (consecutive indices, nothing after DATA_COMPLETE, the last shred
   DATA_COMPLETE, `88 <= size <= 64 + width` as `ShredData::get_data`).
   Original and recovered shreds go through the same code, since both are
   addressed as erasure shards.
5. **Entries** (`SolEntry.parse`): wincode `Vec<Entry>` into entry and
   transaction tables, with Solana's short_vec (canonical compact-u16)
   and both message formats (legacy, and v0 with address table lookups).
   Every length is bounds-checked, and the parse must end exactly at the
   end of the bytes.
6. **Signatures** (`SolEntry.sigverify`): strict ed25519 for every
   signature against the matching static account key over the message
   bytes; the signature count must equal `num_required_signatures`.
7. **Proof of History** (`SolEntry.verifyPoh`): `next_hash` per entry
   (`num_hashes - 1` hashes, then a tick or a record of the entry's
   signature Merkle root, as `hash_signatures`), each compared with the
   entry's hash, from the start hash to Agave's last hash.

Source pin: Agave v4.4.2 `ledger/src/shredder.rs`, `ledger/src/shred.rs`,
`shred/merkle.rs`, `entry/src/entry.rs`, `entry/src/poh.rs`,
`merkle-tree/src/merkle_tree.rs`.

## Tests

`./tests/run_poh.sh` (11/11, about 14 s, most of it 1.6 M SHA-256 for two
full PoH replays):

| Test | Checks |
| --- | --- |
| poh-shreds | 128 shreds verify against the leader; one root per set |
| poh-chain | chained roots: seed, then set 0's root |
| poh-deshred | deshred output equals Agave's `entries.bin`, byte for byte |
| poh-entries | 160 entries, 64 ticks, 192 txs, 256 sigs, 800,000 hashes (Agave's counts) |
| poh-sigverify | 0 failing transactions |
| poh-verify | every entry hash matches; the final hash is Agave's last hash |
| poh-tamper-hash | a flipped bit in entry 77's hash: PoH stops at entry 77 |
| poh-tamper-sig | a flipped bit in a signature: 1 failing tx, and PoH stops at entry 1 (the mixin changes) |
| poh-tamper-count | `num_hashes` of entry 3 plus one: PoH stops at entry 3 |
| poh-truncated | one byte short does not parse; deshred without the last shred is refused |
| poh-recover | all of set 0's data shreds and the even half of set 32's dropped; recovery, deshred, parse, sigverify and PoH all pass again |

A one-bit corruption of a coding shred in the input stream turns
poh-shreds into FAIL (checked by hand while writing this).

## Status, honestly

- Fixture-bound: one slot of two FEC sets from a generator, not a mainnet
  capture. Transactions are system transfers; nothing is executed.
- One deshred range per slot: the slot's data shreds must form one
  DATA_COMPLETE run. Blockstore's split of a slot into several completed
  ranges is not implemented.
- Sigverify uses static account keys only (as Solana does). Lookup
  tables are skipped over, not resolved; the precompile and
  fee-payer checks of sanitize are not implemented.
- Message version 1 and anything other than legacy or v0 is rejected.
- This is tested code, not proved code: no Lean theorems cover this path
  yet.

## Next

1. Run it on a recorded mainnet slot (needs an authorized shred feed, see
   PHASE3-SHREDS "Next slices" 2).
2. Several completed data ranges per slot, and incomplete-slot reporting.
3. Hand the parsed transactions to an SVM (P4 proper).
