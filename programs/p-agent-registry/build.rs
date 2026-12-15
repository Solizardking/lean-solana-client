//! Writes the program's `ID` into `$OUT_DIR/program_id.rs`.
//!
//! The default is the devnet deployment paid by the existing funded key
//! (`Agy1j3o23rcW8JDcDt2ZJWXKSGLziukwK4Ch33eJ1iy7`). Set
//! `P_AGENT_REGISTRY_ID` to another base58 address to build the same program
//! for a different program ID, such as a lease reserved from 0tx.io/draft
//! (`scripts/draft_deploy.py`). No dependencies: the base58 decode is below.

use std::env;
use std::fs;
use std::path::Path;

const DEFAULT_ID: &str = "Agy1j3o23rcW8JDcDt2ZJWXKSGLziukwK4Ch33eJ1iy7";
const ALPHABET: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

fn decode_base58(s: &str) -> Result<Vec<u8>, String> {
    let mut bytes: Vec<u8> = Vec::new();
    for c in s.bytes() {
        let mut carry = ALPHABET
            .iter()
            .position(|&a| a == c)
            .ok_or_else(|| format!("invalid base58 character {:?}", c as char))?
            as u32;
        for b in bytes.iter_mut().rev() {
            carry += (*b as u32) * 58;
            *b = (carry & 0xff) as u8;
            carry >>= 8;
        }
        while carry > 0 {
            bytes.insert(0, (carry & 0xff) as u8);
            carry >>= 8;
        }
    }
    let zeros = s.bytes().take_while(|&c| c == b'1').count();
    let mut out = vec![0u8; zeros];
    out.extend(bytes);
    Ok(out)
}

fn main() {
    println!("cargo:rerun-if-env-changed=P_AGENT_REGISTRY_ID");
    println!("cargo:rerun-if-changed=build.rs");

    let id = env::var("P_AGENT_REGISTRY_ID").unwrap_or_else(|_| DEFAULT_ID.to_string());
    let id = id.trim();
    let bytes = decode_base58(id).unwrap_or_else(|e| panic!("P_AGENT_REGISTRY_ID {id:?}: {e}"));
    assert!(
        bytes.len() == 32,
        "P_AGENT_REGISTRY_ID {id:?} decodes to {} bytes, expected 32",
        bytes.len()
    );

    let list = bytes
        .iter()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let src = format!(
        "/// Program address this binary was built for: `{id}`.\n\
         pub const ID: Pubkey = [{list}];\n\
         /// `ID` in base58.\n\
         pub const ID_BASE58: &str = \"{id}\";\n"
    );
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("program_id.rs");
    fs::write(out, src).unwrap();
}
