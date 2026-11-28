//! Agave-side fixture generator for the Lean vote encoder tests.
//!
//! Every byte emitted here is produced by Agave's own Rust crates --
//! `solana-vote-interface` 6.1.0 (the version `solana-vote-program`
//! 4.3.0, Agave v4.3.0, depends on and re-exports as `vote_instruction`
//! / `state`) for the instruction data, and `solana-transaction` /
//! `solana-message` at Agave v4.3.0's locked versions for the signed
//! transactions. Nothing is hand-serialized in this file: instruction
//! data comes from `vote_instruction::update_vote_state{,_switch}`
//! (which uses `Instruction::new_with_bincode`), and transaction bytes
//! from `bincode::serialize(&Transaction)`.
//!
//! Inputs deliberately match the pre-existing Lean/Python vectors
//! (authority seed 0x22*32, vote account 0x33*32, blockhash 0x44*32,
//! update hash 0xAA*32) so the Agave bytes are directly comparable
//! against both. New inputs: switch proof hash 0xBB*32; the 31-lockout
//! tower uses slots 2000..=2030 with confirmation counts 31..=1 (deque
//! order: oldest first, as a real Tower snapshot), root 1969,
//! timestamp 1700000000.
//!
//! Usage: vote-fixtures <output-dir>

use std::collections::VecDeque;
use std::fs;
use std::path::PathBuf;

use ed25519_dalek::{Signer as _, SigningKey, Verifier as _, VerifyingKey};
use solana_hash::Hash;
use solana_keypair::Keypair;
use solana_pubkey::Pubkey;
use solana_transaction::Transaction;
use solana_vote_interface::{
    instruction::{update_vote_state, update_vote_state_switch, VoteInstruction},
    state::{Lockout, VoteStateUpdate},
};

fn lockouts(pairs: &[(u64, u32)]) -> VecDeque<Lockout> {
    pairs
        .iter()
        .map(|&(slot, cc)| Lockout::new_with_confirmation_count(slot, cc))
        .collect()
}

/// Serialize a transaction to wire bytes two independent ways -- the
/// classic serde/bincode path and the SDK's newer wincode path -- and
/// require byte agreement before either is trusted as a fixture.
fn serialize_tx(tx: &Transaction) -> Vec<u8> {
    let via_bincode = bincode::serialize(tx).expect("bincode serialize tx");
    let via_wincode = wincode::serialize(tx).expect("wincode serialize tx");
    assert_eq!(
        via_bincode, via_wincode,
        "bincode and wincode tx encodings disagree"
    );
    via_bincode
}

fn write(outdir: &PathBuf, name: &str, bytes: &[u8]) {
    fs::write(outdir.join(name), bytes).expect("write fixture");
    println!("{name}: {} bytes", bytes.len());
}

/// Agave-side sanity: the instruction data must bincode-decode back into
/// a `VoteInstruction` and re-serialize to the identical bytes, and any
/// transaction must pass `Transaction::verify` plus an independent
/// ed25519-dalek verification of its signature over its message.
fn check_instruction_data(data: &[u8]) {
    let decoded: VoteInstruction =
        bincode::deserialize(data).expect("Agave bincode decode of own instruction data");
    let reencoded = bincode::serialize(&decoded).expect("re-encode");
    assert_eq!(reencoded, data, "bincode round-trip mismatch");
}

fn check_tx(tx_bytes: &[u8], verifying_key: &VerifyingKey) {
    assert_eq!(tx_bytes[0], 1, "exactly one signature");
    let sig = ed25519_dalek::Signature::from_bytes(
        tx_bytes[1..65].try_into().expect("signature slice"),
    );
    let message = &tx_bytes[65..];
    verifying_key
        .verify(message, &sig)
        .expect("dalek signature verification of Agave-built tx");
    // The wire bytes must equal the canonical manual assembly:
    // shortvec(1) || signature || message, with the dalek signature
    // over the message produced independently here.
    let signing_key = SigningKey::from_bytes(&[0x22u8; 32]);
    let sig2 = signing_key.sign(message);
    let mut manual = vec![1u8];
    manual.extend_from_slice(&sig2.to_bytes());
    manual.extend_from_slice(message);
    assert_eq!(manual, tx_bytes, "manual assembly != bincode tx bytes");
}

fn main() {
    let outdir = PathBuf::from(
        std::env::args()
            .nth(1)
            .expect("usage: vote-fixtures <output-dir>"),
    );
    fs::create_dir_all(&outdir).expect("create output dir");

    // Fixed inputs (see module docs).
    let seed = [0x22u8; 32];
    let authority = Keypair::new_from_array(seed);
    let signing_key = SigningKey::from_bytes(&seed);
    let verifying_key = signing_key.verifying_key();
    let authority_pk = Pubkey::new_from_array(verifying_key.to_bytes());
    assert_eq!(
        &authority.to_bytes()[32..],
        &verifying_key.to_bytes(),
        "keypair pubkey must equal dalek-derived pubkey"
    );
    let vote_account = Pubkey::new_from_array([0x33u8; 32]);
    let blockhash = Hash::new_from_array([0x44u8; 32]);
    let update_hash = Hash::new_from_array([0xAAu8; 32]);
    let proof_hash = Hash::new_from_array([0xBBu8; 32]);

    // ---- Vector 1 inputs (same as the existing Lean/Python vectors) --
    let update1 = VoteStateUpdate {
        lockouts: lockouts(&[(100, 1), (101, 2)]),
        root: Some(99),
        hash: update_hash.clone(),
        timestamp: None,
    };
    let ix1 = update_vote_state(&vote_account, &authority_pk, update1.clone());
    assert_eq!(ix1.data.len(), 78, "update data length");
    assert_eq!(&ix1.data[0..4], &8u32.to_le_bytes(), "discriminant 8");
    check_instruction_data(&ix1.data);
    write(&outdir, "upd_data1.bin", &ix1.data);

    let mut tx1 = Transaction::new_with_payer(&[ix1], Some(&authority_pk));
    tx1.sign(&[&authority], blockhash.clone());
    assert!(tx1.verify().is_ok(), "Agave Transaction::verify (tx1)");
    let tx1_bytes = serialize_tx(&tx1);
    assert_eq!(tx1_bytes.len(), 281, "tx1 length");
    check_tx(&tx1_bytes, &verifying_key);
    write(&outdir, "upd1_tx.bin", &tx1_bytes);

    // ---- UpdateVoteStateSwitch (previously no vector anywhere) -------
    let ix_switch =
        update_vote_state_switch(&vote_account, &authority_pk, update1, proof_hash);
    assert_eq!(ix_switch.data.len(), 110, "switch data length");
    assert_eq!(
        &ix_switch.data[0..4],
        &9u32.to_le_bytes(),
        "discriminant 9"
    );
    assert_eq!(
        &ix_switch.data[78..],
        &[0xBBu8; 32],
        "switch proof hash is the trailing 32 bytes"
    );
    check_instruction_data(&ix_switch.data);
    write(&outdir, "upd_switch_data.bin", &ix_switch.data);

    // ---- Full 31-lockout tower (multi-byte shortvec data length) -----
    let tower: Vec<(u64, u32)> = (0..31u64)
        .map(|i| (2000 + i, (31 - i) as u32))
        .collect();
    let update31 = VoteStateUpdate {
        lockouts: lockouts(&tower),
        root: Some(1969),
        hash: update_hash,
        timestamp: Some(1_700_000_000),
    };
    let ix31 = update_vote_state(&vote_account, &authority_pk, update31);
    assert_eq!(ix31.data.len(), 434, "31-lockout data length");
    check_instruction_data(&ix31.data);
    write(&outdir, "upd31_data.bin", &ix31.data);

    let mut tx31 = Transaction::new_with_payer(&[ix31], Some(&authority_pk));
    tx31.sign(&[&authority], blockhash);
    assert!(tx31.verify().is_ok(), "Agave Transaction::verify (tx31)");
    let tx31_bytes = serialize_tx(&tx31);
    assert_eq!(tx31_bytes.len(), 638, "tx31 length");
    check_tx(&tx31_bytes, &verifying_key);
    write(&outdir, "upd31_tx.bin", &tx31_bytes);

    println!("all Agave-side self-checks passed");
}
