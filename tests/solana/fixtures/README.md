# Agave-produced vote fixtures

These binaries are the independent-implementation anchors for the Lean
vote encoder tests (`tests/solana/vectors.lean`, driven by
`tests/run_vote.sh`). Every byte was produced by Agave's own Rust
crates — nothing here is hand-serialized.

## Provenance

- **Target release: Agave v4.3.0** (the version installed on this
  machine: `solana-keygen 4.3.0 (src:825efd18; feat:c9ad34d2,
  client:Agave)`; Agave's `rust-toolchain.toml` at that tag pins Rust
  1.97.1 — not installed here; fixtures were built with the installed
  **rustc 1.96.0**. The bincode wire layout is compiler-independent.)
- **Generator:** `scripts/vote_fixtures/` (Rust). Instruction data
  comes from `solana_vote_interface::instruction::{update_vote_state,
  update_vote_state_switch}` (which serialize via
  `Instruction::new_with_bincode`); transactions are
  `solana_transaction::Transaction`s signed by the authority keypair
  and serialized to wire bytes. The generator asserts, before writing
  anything: bincode round-trip decode of each instruction's data back
  into `VoteInstruction`, `Transaction::verify()`, an independent
  ed25519-dalek verification of each signature, manual-assembly
  equality of the wire format, and byte agreement between the
  serde/bincode and wincode serializations of each transaction.
- **Crate versions** (pins mirror Agave v4.3.0's own workspace
  `Cargo.lock`, fetched from github.com/anza-xyz/agave at tag
  v4.3.0; full resolved set is in `scripts/vote_fixtures/Cargo.lock`):
  - `solana-vote-interface` **6.1.0** — the exact version
    `solana-vote-program` 4.3.0 depends on and re-exports as
    `vote_instruction` / `state`; owns the builders and the
    `VoteStateUpdate` / `Lockout` types.
  - `solana-transaction` **4.2.0**, `solana-message` **4.5.0**,
    `solana-keypair` **3.1.2**, `solana-pubkey` **4.3.0**,
    `solana-hash` **4.6.0**, `solana-signer` **3.0.1**,
    `bincode` **1.3.3**, `ed25519-dalek` **2.2.0**,
    `wincode` **0.6.3**.
  - One deviation: `solana-instruction` resolved to **4.0.0**
    (vote-interface 6.1.0's requirement) where Agave's workspace lock
    holds 3.5.0. Instruction *data* bytes come solely from
    vote-interface + bincode; the account-meta compilation the
    instruction version does affect is independently pinned by the
    byte-exact message agreement with the Python vectors (below).

## Fixtures

Fixed inputs (test-only, valueless; shared with the Python vectors):
authority seed `0x22*32`, vote account `0x33*32`, blockhash
`0x44*32`, update hash `0xAA*32`. New: switch proof hash `0xBB*32`.

| file | contents | sha256 |
| --- | --- | --- |
| `upd_data1.bin` (78 B) | `UpdateVoteState` data: lockouts [(100,1),(101,2)], root Some(99), no timestamp | `aa49c1bbe51148692021ec3d3b937d851e3a14b01d525438e9bee68ce77d1f08` |
| `upd1_tx.bin` (281 B) | full signed transaction carrying `upd_data1.bin` | `4946d24c616944cc6304768e26b5d1ee3d18d1548ec2c3a2b696e2f0004ac9ff` |
| `upd_switch_data.bin` (110 B) | `UpdateVoteStateSwitch` data: same update, discriminant 9, trailing proof hash `0xBB*32` | `489585ffec9fb218c03086d1850d03d1d08a2ab08abda6e92d2c854043b97a14` |
| `upd31_data.bin` (434 B) | `UpdateVoteState` data: 31 lockouts, slots 2000..=2030, confirmation counts 31..=1 (oldest first, as a Tower snapshot), root Some(1969), timestamp Some(1700000000) | `b75c037852dc75183bd630127a2e3a6c782cda68a915c7f416e66ecf11795684` |
| `upd31_tx.bin` (638 B) | full signed transaction carrying `upd31_data.bin` (two-byte shortvec data length `b2 03`) | `13a7f26613b28d27ee91c8512ffd754af66478d6617c06d6f351b2efa021409f` |

Cross-checks recorded when the fixtures were generated (2026-11-28):
Agave's `upd_data1.bin` is byte-identical to the hand-computed Python
bincode in `scripts/gen_vote_expected.py`, and the message inside
`upd1_tx.bin` is byte-identical to that script's expected vote message
— three independent constructions (Python, Agave Rust, Lean) agree on
every overlapping byte.

## Regeneration

```sh
cd scripts/vote_fixtures
cargo run --release -- ../../tests/solana/fixtures
```

(requires a Rust toolchain; `Cargo.lock` pins the dependency set.
`tests/run_vote.sh` does **not** regenerate these — it only transcribes
them via `scripts/gen_vote_expected_agave.py`, so the test suite runs
without cargo.)
