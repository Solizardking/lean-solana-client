//! Deterministic, public test seed. Never use this key for an account.
use clawd_pq_verifier::commitment::inclusion_proof;
use clawd_pq_verifier::registry_intent::Intent;
use clawd_pq_verifier::{PqPublicKey, SchemeId, authority_commitment};
use ml_dsa::{MlDsa44, SigningKey};
use std::io::Read;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let mut input = [0; 64];
    std::io::stdin().read_exact(&mut input).unwrap();
    let signer = SigningKey::<MlDsa44>::from_seed(&[42u8; 32].into());
    let key = PqPublicKey {
        scheme: SchemeId::ML_DSA_44,
        key: signer.expanded_key().verifying_key().encode().to_vec(),
    };
    let keys = [key.clone()];
    let authority = [4; 32];
    let commitment = authority_commitment(&authority, &keys).unwrap();
    let intent = Intent {
        genesis: input[..32].try_into().unwrap(),
        registry: input[32..].try_into().unwrap(),
        authority,
        commitment,
        verifier: [3; 32],
        action_digest: [5; 32],
        nonce: 7,
        expires_slot: 15,
    };
    let signature = signer.expanded_key()
        .sign_deterministic(&intent.signing_bytes(), &[]).unwrap().encode();
    println!("{}", hex(&commitment));
    println!("{}", hex(&key.key));
    println!("{}", hex(&signature));
    println!("{}", hex(&inclusion_proof(&keys, 0).unwrap().to_bytes()));
}
