//! Writes one slot of real Solana entries, shredded by Agave v4.4.2's own
//! `Shredder`, to tests/poh/fixtures/ (see the README there). Fixed,
//! valueless inputs: leader secret 0x55*32, slot 1001 (parent 1000), version
//! 50093, chained Merkle root 0x77*32, start hash 0x42*32, 64 ticks of 12,500
//! hashes. Transactions are system transfers signed by fixed test keys:
//! single-signer legacy, two-signer legacy, and v0 with an address lookup
//! table. Nothing here is sent anywhere.
//!
//! Before writing, the generator asserts: every entry verifies against the
//! previous hash (Agave's `Entry::verify`); every transaction's signatures
//! verify (`VersionedTransaction::verify_and_hash_message`); every shred passes
//! Agave's `Shred::verify(leader)`; and Agave's `Shredder::deshred` of the
//! data shreds, wincode-deserialized, gives back exactly these entries.
use {
    solana_entry::entry::{next_versioned_entry, Entry},
    solana_hash::Hash,
    solana_keypair::Keypair,
    solana_ledger::shred::{ProcessShredsStats, ReedSolomonCache, Shred, Shredder},
    solana_message::{v0, AddressLookupTableAccount, Message, VersionedMessage},
    solana_pubkey::Pubkey,
    solana_signer::Signer,
    solana_system_interface::instruction::transfer,
    solana_transaction::{versioned::VersionedTransaction, Transaction},
    std::{fs, path::PathBuf},
};

const HASHES_PER_TICK: u64 = 12_500;
const TICKS: u64 = 64;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    let out = PathBuf::from(std::env::args().nth(1).expect("usage: poh-fixtures OUT_DIR"));
    fs::create_dir_all(&out).unwrap();
    let leader = Keypair::new_from_array([0x55; 32]);
    let payers: Vec<Keypair> = (0..8u8).map(|i| Keypair::new_from_array([0x10 + i; 32])).collect();
    let dests: Vec<Pubkey> = (0..16u8).map(|i| Pubkey::new_from_array([0xA0 + i; 32])).collect();
    let start = Hash::new_from_array([0x42; 32]);
    let blockhash = start;

    // Transactions, deterministic. Kind cycles: legacy 1-signer, legacy
    // 2-signer, v0 with one lookup table.
    let make_tx = |n: u64| -> VersionedTransaction {
        let a = &payers[(n % 8) as usize];
        let b = &payers[((n + 3) % 8) as usize];
        let to = dests[(n % 16) as usize];
        match n % 3 {
            0 => Transaction::new_signed_with_payer(
                &[transfer(&a.pubkey(), &to, 1_000 + n)],
                Some(&a.pubkey()),
                &[a],
                blockhash,
            )
            .into(),
            1 => Transaction::new(
                &[a, b],
                Message::new(
                    &[transfer(&a.pubkey(), &to, 2_000 + n), transfer(&b.pubkey(), &to, 3_000 + n)],
                    Some(&a.pubkey()),
                ),
                blockhash,
            )
            .into(),
            _ => {
                let table = AddressLookupTableAccount {
                    key: Pubkey::new_from_array([0xEE; 32]),
                    addresses: dests.clone(),
                };
                let msg = v0::Message::try_compile(
                    &a.pubkey(),
                    &[transfer(&a.pubkey(), &to, 4_000 + n)],
                    &[table],
                    blockhash,
                )
                .unwrap();
                VersionedTransaction::try_new(VersionedMessage::V0(msg), &[a]).unwrap()
            }
        }
    };

    // 64 ticks. In tick t, t % 4 transaction entries come first, each of
    // 1..=3 transactions and 100 + 7t hashes; the tick takes the rest.
    let mut entries: Vec<Entry> = Vec::new();
    let mut hash = start;
    let mut ntx = 0u64;
    for t in 0..TICKS {
        let mut used = 0;
        for k in 0..(t % 4) {
            let count = 1 + (t + k) % 3;
            let txs: Vec<VersionedTransaction> = (0..count).map(|_| { ntx += 1; make_tx(ntx) }).collect();
            let nh = 100 + 7 * t;
            let e = next_versioned_entry(&hash, nh, txs);
            hash = e.hash;
            used += nh;
            entries.push(e);
        }
        let e = next_versioned_entry(&hash, HASHES_PER_TICK - used, vec![]);
        hash = e.hash;
        entries.push(e);
    }

    // Agave's own checks on the entries.
    let mut prev = start;
    let mut nsig = 0usize;
    for e in &entries {
        assert!(e.verify(&prev), "Entry::verify");
        for tx in &e.transactions {
            tx.verify_and_hash_message().expect("tx signatures");
            nsig += tx.signatures.len();
        }
        prev = e.hash;
    }

    let shredder = Shredder::new(1001, 1000, 0, 50093).unwrap();
    let shreds = shredder.make_merkle_shreds_from_entries(
        &leader,
        &entries,
        true,
        Hash::new_from_array([0x77; 32]),
        0,
        0,
        &ReedSolomonCache::default(),
        &mut ProcessShredsStats::default(),
    );
    let mut data: Vec<&Shred> = shreds.iter().filter(|s| s.is_data()).collect();
    data.sort_by_key(|s| s.index());
    let bytes = Shredder::deshred(data.iter().map(|s| s.payload().as_ref() as &[u8])).unwrap();
    let back: Vec<Entry> = wincode::deserialize(&bytes).unwrap();
    assert_eq!(back, entries, "deshred round trip");
    let serialized = wincode::serialize(&entries).unwrap();
    assert_eq!(serialized, bytes, "deshred bytes are the serialized entries");

    let mut manifest = String::new();
    let (mut nd, mut nc) = (0, 0);
    for s in &shreds {
        let p: &[u8] = s.payload().as_ref();
        assert!(s.verify(&leader.pubkey()), "Agave shred verify");
        let kind = if s.is_data() { nd += 1; "data" } else { nc += 1; "code" };
        let name = format!("{kind}_{:03}.bin", s.index());
        fs::write(out.join(&name), p).unwrap();
        manifest.push_str(&format!(
            "{name} kind={kind} index={} fec_set_index={} len={} merkle_root={}\n",
            s.index(),
            s.fec_set_index(),
            p.len(),
            hex(s.merkle_root().unwrap().as_ref())
        ));
    }
    fs::write(out.join("leader.bin"), leader.pubkey().to_bytes()).unwrap();
    fs::write(out.join("MANIFEST.txt"), &manifest).unwrap();
    fs::write(out.join("entries.bin"), &serialized).unwrap();
    let ntxs: usize = entries.iter().map(|e| e.transactions.len()).sum();
    fs::write(
        out.join("SUMMARY.txt"),
        format!(
            "start_hash={}\nlast_hash={}\nentries={}\nticks={}\ntransactions={}\nsignatures={}\nhashes={}\nentries_bytes={}\ndata_shreds={nd}\ncode_shreds={nc}\nchained_root_seed={}\n",
            hex(start.as_ref()),
            hex(hash.as_ref()),
            entries.len(),
            TICKS,
            ntxs,
            nsig,
            entries.iter().map(|e| e.num_hashes).sum::<u64>(),
            serialized.len(),
            hex(&[0x77u8; 32])
        ),
    )
    .unwrap();
    println!(
        "wrote {} entries ({} txs, {} sigs) as {nd} data + {nc} code shreds; all checks passed",
        entries.len(),
        ntxs,
        nsig
    );
}
