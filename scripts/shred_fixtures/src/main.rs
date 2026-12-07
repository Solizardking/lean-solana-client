//! Writes real Merkle shreds made by Agave v4.4.2's own `Shredder` to
//! tests/shred/fixtures/ (see the README there). Fixed, valueless inputs:
//! leader secret 0x55*32, slot 1000 (parent 999), version 50093, chained
//! Merkle root 0x77*32, data = 3000 bytes of (i * 7) % 251.
//!
//! Before writing, every shred is checked three ways: Agave's own
//! `Shred::verify(leader)`, a `Shred::new_from_serialized_shred` round trip,
//! and an independent ed25519-dalek strict verification of the signature
//! over Agave's reported Merkle root.
use {
    ed25519_dalek::{Signature, VerifyingKey},
    solana_hash::Hash,
    solana_keypair::Keypair,
    solana_ledger::shred::{ProcessShredsStats, ReedSolomonCache, Shred, Shredder},
    solana_signer::Signer,
    std::{fs, path::PathBuf},
};

fn main() {
    let out = PathBuf::from(std::env::args().nth(1).expect("usage: shred-fixtures OUT_DIR"));
    fs::create_dir_all(&out).unwrap();
    let keypair = Keypair::new_from_array([0x55; 32]);
    let leader = keypair.pubkey();
    let data: Vec<u8> = (0..3000u32).map(|i| ((i * 7) % 251) as u8).collect();
    let shredder = Shredder::new(1000, 999, 0, 50093).unwrap();
    let shreds = shredder
        .make_shreds_from_data_slice(
            &keypair,
            &data,
            true,
            Hash::new_from_array([0x77; 32]),
            0,
            0,
            &ReedSolomonCache::default(),
            &mut ProcessShredsStats::default(),
        )
        .unwrap();
    let vk = VerifyingKey::from_bytes(&leader.to_bytes()).unwrap();
    let mut manifest = String::new();
    let (mut nd, mut nc) = (0, 0);
    for s in &shreds {
        let bytes: &[u8] = s.payload().as_ref();
        assert!(s.verify(&leader), "Agave verify failed");
        let back = Shred::new_from_serialized_shred(bytes.to_vec()).unwrap();
        assert_eq!(back.payload().as_ref() as &[u8], bytes, "round trip");
        let root = s.merkle_root().unwrap();
        let sig = Signature::from_bytes(&<[u8; 64]>::try_from(&bytes[..64]).unwrap());
        vk.verify_strict(root.as_ref(), &sig).expect("dalek verify_strict");
        let kind = if s.is_data() { nd += 1; "data" } else { nc += 1; "code" };
        let name = format!("{kind}_{:02}.bin", s.index());
        fs::write(out.join(&name), bytes).unwrap();
        manifest.push_str(&format!(
            "{name} kind={kind} index={} fec_set_index={} len={} variant=0x{:02x} merkle_root={}\n",
            s.index(), s.fec_set_index(), bytes.len(), bytes[64],
            root.as_ref().iter().map(|b| format!("{b:02x}")).collect::<String>()
        ));
    }
    fs::write(out.join("leader.bin"), leader.to_bytes()).unwrap();
    fs::write(out.join("MANIFEST.txt"), &manifest).unwrap();
    println!("wrote {} data + {} code shreds, all verified by Agave and ed25519-dalek", nd, nc);
}
