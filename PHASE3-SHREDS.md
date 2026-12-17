# Phase 3 (shreds, slice 1): Merkle shred parser and verifier in pure Lean

*Written Dec 7, 2026. Read-only: parse one shred, recompute its FEC set's
Merkle root from the proof inside the shred, check the leader's signature
over that root. No erasure recovery, no entry reassembly, no networking yet.*

## Source pin

Every layout rule here was read from **Agave v4.4.2** (the version mainnet
runs), fetched from raw.githubusercontent.com/anza-xyz/agave/v4.4.2 during
this slice: `ledger/src/shred.rs`, `shred/merkle.rs`,
`shred/merkle_tree.rs`, `shred/shred_data.rs`, `shred/shred_code.rs`.

| Rule | Value in 4.4.2 |
|---|---|
| Common header (83 B, LE) | signature[64], variant u8, slot u64, index u32, version u16, fec_set_index u32 |
| Data header (to 88 B) | parent_offset u16, flags u8, size u16 |
| Code header (to 89 B) | num_data_shreds u16, num_coding_shreds u16, position u16 |
| Variants accepted | 0x6? Merkle code, 0x7? code resigned, 0x9? Merkle data, 0xB? data resigned; low nibble = proof size. Legacy 0xA5/0x5A rejected (only chained variants exist now) |
| Payload sizes | data 1203, code 1228 (PACKET_DATA_SIZE − nonce); longer packets are truncated |
| Proof offset | payload − 20·proof_size − 64·resigned; chained Merkle root sits in the 32 bytes before it |
| Leaf | sha256(`\x00SOLANA_MERKLE_SHREDS_LEAF` ‖ payload[64..proof_offset]) |
| Node | sha256(`\x01SOLANA_MERKLE_SHREDS_NODE` ‖ left[..20] ‖ right[..20]); odd levels pair the last node with itself |
| Shard index | data: index − fec_set_index; code: num_data_shreds + position (< data + code) |
| Signed data | the 32-byte Merkle root; checked with strict ed25519 (Agave's `Signature::verify`) |

## What shipped

| Piece | Where |
|---|---|
| Parser, Merkle root, verifier | `prog/shred/shred.lean` (`Shred.parse`, `Shred.merkleRoot`, `Shred.verify`) |
| Vector generator | `scripts/gen_shred_expected.py`: builds a signed 3-data + 2-code FEC set (proof size 3, so the odd-level duplication path is exercised); the tree is built bottom-up like `MerkleTree::try_new_with_len`, while the Lean side walks each shred's proof; pure-Python ed25519 signing self-checked against RFC 8032 TEST 1 |
| Tests | `tests/shred/vectors.lean`, `tests/run_shred.sh` (6 tests: parse-data, parse-code, merkle-root, leader-sig, tamper, reject); also in `bench.sh` and CI |
| Agave fixture | `tests/shred/fixtures/`: 64 real shreds (one 32:32 FEC set: proof size 6, resigned, last in slot) written by Agave v4.4.2's own `Shredder` through `scripts/shred_fixtures` (solana-ledger =4.4.2 with Agave's own lockfile pins and rocksdb patch, rustc 1.98.1 as Agave pins). Before writing, every shred passed Agave's `Shred::verify`, a deserialize round trip and ed25519-dalek `verify_strict` over Agave's root. Provenance in the fixture README |
| Operator CLI (Dec 10) | `scripts/lean_shred_verify.py` (`lean-shred-verify`): raw files, directories or pcaps plus a trusted leader schedule in → one `lsc.shred-batch-receipt.v1` JSON receipt out (per slot and FEC set: signed Merkle root, leader-signature result, conflicting signed roots, completeness; every rejected input with its reason; the checks not performed). `tests/shred/batch_test.py` (13 tests). `scripts/release_shred_verifier.sh` builds a pinned Linux x86-64 tarball: backend built twice and compared, tests run, deterministic archive, self-test from an unpacked copy. Operator guide: [docs/SHRED-VERIFIER.md](docs/SHRED-VERIFIER.md) |
| Agave tests | `tests/shred/agave.lean` (5 tests: agave-parse, agave-root, agave-sig, agave-data, agave-tamper), fed on stdin by `scripts/shred_agave_bin.py`, which only transcribes the bytes plus Agave's own kind, index and root labels |

Sanity checks mirrored from Agave: payload length, LAST_SHRED_IN_SLOT
requires DATA_COMPLETE_SHRED, data size within headers..=headers+capacity,
index ≥ fec_set_index, code position < num_coding_shreds. Not yet mirrored:
the per-slot index caps (MAX_DATA/CODE_SHREDS_PER_SLOT), parent-offset
checks, and the retransmitter signature on resigned shreds.

## Status, honestly

- Compiled and run on Dec 7, 2026 (Lean 4.36.0, this repo's lsc):
  `./tests/run_shred.sh` passes 6/6 on the Python-built set and 5/5 on the
  64 Agave shreds. CI has not run it yet: GitHub Actions jobs on this
  repository are not starting (an account billing lock), so the CI step is
  wired but unexercised.
- The Python generator and the parser share one reading of Agave's source.
  The Agave fixture removes that shared reading for everything the tests
  cover: Agave built and signed the bytes and reported the Merkle root that
  the Lean proof walk has to reproduce.
- The Agave tests were mutation-checked once (Dec 7, by editing the stdin
  stream): flipping Agave's root label, the leader key, or one body, parity
  or proof byte; dropping, reordering or mislabelling a shred; and changing
  data_31's flags each made the expected tests fail. Flipping a
  retransmitter-signature byte made none fail, as documented below.
- The retransmitter signature on resigned shreds is not checked.
  `agave-tamper` pins today's behaviour: a flipped byte there does not
  affect the leader check, because the field lies outside the Merkle leaf,
  exactly as in Agave.
- Still to do as a third source: shreds captured off mainnet Turbine on the
  Fly host, verified against the slot leader's identity.

## Offline recovery fixture

Run `bash scripts/build_shred_receipt.sh`, then
`python3 -I tests/shred/replay_fixture_test.py`. Against the existing pinned
Agave v4.4.2 fixture, the Python reference recovers a single resigned 32:32 FEC
batch from leader-verified shreds and compares the reconstructed 3,000 bytes
against the known Agave generator input. The tests include recovering from
coding shreds alone, mixed loss with reordering, insufficient or duplicate
shards, corrupt input, and incorrect pins. The fixture contains synthetic
bytes, not serialized Solana entries. This is not a Lean proof, multi-batch
slot reassembly, a mainnet capture, ledger replay, or a voting path.

## Next slices

1. Port the bounded offline FEC reference to Lean and compare it against
   Agave for every supported shred layout.
2. A mainnet Turbine capture as a third vector source, run through
   `lean-shred-verify` against the epoch's schedule from our own node. Needs
   an authorized raw-shred feed; the Fly service exposes gossip only.
3. Reassemble data shreds into entries for a slot; report incomplete slots.
4. A UDP receiver on the Fly host feeding the dashboard: shreds/s, verified,
   rejected by reason.
