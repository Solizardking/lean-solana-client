//! Private stdin adapter for the companion Python CLI; not an authorization service.
#![forbid(unsafe_code)]

use clawd_pq_verifier::registry_intent::{Expected, Intent, verify_and_advance};
use clawd_pq_verifier::{InclusionProof, PqPublicKey, RegistryRecord, SchemeId};
use std::io::{Read, stdin};

const MAX_FRAME: u64 = 4400;

fn read<const N: usize>(input: &mut &[u8]) -> Result<[u8; N], String> {
    let mut bytes = [0; N];
    input.read_exact(&mut bytes).map_err(|_| "short frame".to_owned())?;
    Ok(bytes)
}

fn word(input: &mut &[u8]) -> Result<u64, String> {
    Ok(u64::from_le_bytes(read(input)?))
}

fn verify(mut input: &[u8]) -> Result<(), String> {
    let genesis = read(&mut input)?;
    let registry = read(&mut input)?;
    let verifier = read(&mut input)?;
    let authority = read(&mut input)?;
    let action_digest = read(&mut input)?;
    let commitment = read(&mut input)?;
    let intent = Intent {
        genesis, registry, verifier, authority, commitment, action_digest,
        nonce: word(&mut input)?,
        expires_slot: word(&mut input)?,
    };
    let expected = Expected {
        genesis, registry, verifier, authority, action_digest,
        current_slot: word(&mut input)?,
    };
    let next_nonce = word(&mut input)?;
    let count = read::<1>(&mut input)?[0];
    if !(1..=8).contains(&count) {
        return Err("invalid registered scheme count".into());
    }
    let mut schemes = Vec::with_capacity(count.into());
    for _ in 0..count {
        schemes.push(SchemeId(u16::from_le_bytes(read(&mut input)?)));
    }
    clawd_pq_verifier::commitment::validate_scheme_list(&schemes)
        .map_err(|_| "invalid registry schemes".to_owned())?;
    let record = RegistryRecord { authority, commitment, schemes };
    let key = PqPublicKey {
        scheme: SchemeId::ML_DSA_44,
        key: read::<1312>(&mut input)?.to_vec(),
    };
    let signature = read::<2420>(&mut input)?;
    let proof = InclusionProof::from_bytes(input).map_err(|_| "invalid inclusion proof".to_owned())?;
    // The caller's nonce is copied; nothing is persisted or consumed here.
    verify_and_advance(&intent, &expected, &record, &key, &proof, &signature, &mut { next_nonce })
        .map_err(|e| format!("{e:?}"))
}

fn main() -> std::process::ExitCode {
    let mut frame = Vec::new();
    let result = stdin().lock().take(MAX_FRAME + 1).read_to_end(&mut frame)
        .map_err(|_| "stdin read failed".to_owned())
        .and_then(|n| {
            if n as u64 > MAX_FRAME {
                return Err("frame too large".into());
            }
            verify(&frame)
        });
    match result {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            std::process::ExitCode::FAILURE
        }
    }
}
