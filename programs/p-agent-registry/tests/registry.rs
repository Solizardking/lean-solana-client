//! Drives `process_instruction` through Pinocchio's real input parser.
//! Vectors are the JSON emitted by `Metaplex/Vectors.lean`.

use pinocchio::account_info::AccountInfo;
use pinocchio::entrypoint::deserialize;
use pinocchio::program_error::ProgramError;
use p_agent_registry::{process_instruction, ID};
use std::mem::MaybeUninit;

const ACCOUNT_HEADER: usize = 88;
const MAX_PERMITTED_DATA_INCREASE: usize = 10 * 1024;
const STATIC_ACCOUNT_DATA: usize = ACCOUNT_HEADER + MAX_PERMITTED_DATA_INCREASE;

struct Vectors {
    register_tag: u8,
    bind_tag: u8,
    account_len: usize,
    token_tag_offset: usize,
    token_offset: usize,
    token_already_set: u32,
    p_token_steps: Vec<String>,
    p_token_asset: Vec<u8>,
    p_token_is_null: bool,
    expect_account: Vec<u8>,
    bind_steps: Vec<String>,
    bind_asset: Vec<u8>,
    bind_mint: Vec<u8>,
    reject_second: bool,
}

fn find_key<'a>(json: &'a str, key: &str) -> &'a str {
    let pat = format!("\"{key}\"");
    let i = json
        .find(&pat)
        .unwrap_or_else(|| panic!("missing key {key}"));
    &json[i + pat.len()..]
}

fn parse_u32(rest: &str) -> u32 {
    let s = rest.trim_start_matches(|c: char| c == ':' || c.is_whitespace());
    let end = s
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(s.len());
    s[..end].parse().expect("number")
}

fn parse_u8_array(rest: &str) -> Vec<u8> {
    let s = rest.trim_start_matches(|c: char| c == ':' || c.is_whitespace());
    assert!(s.starts_with('['), "expected array");
    let end = s.find(']').expect("array end");
    s[1..end]
        .split(',')
        .filter(|part| !part.trim().is_empty())
        .map(|part| part.trim().parse::<u8>().expect("byte"))
        .collect()
}

fn parse_string_array(rest: &str) -> Vec<String> {
    let s = rest.trim_start_matches(|c: char| c == ':' || c.is_whitespace());
    assert!(s.starts_with('['), "expected array");
    let end = s.find(']').expect("array end");
    s[1..end]
        .split(',')
        .filter(|part| !part.trim().is_empty())
        .map(|part| part.trim().trim_matches('"').to_string())
        .collect()
}

fn object_after<'a>(json: &'a str, key: &str) -> &'a str {
    let rest = find_key(json, key);
    let start = rest.find('{').expect("object");
    let mut depth = 0i32;
    for (i, c) in rest[start..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return &rest[start..=start + i];
                }
            }
            _ => {}
        }
    }
    panic!("unclosed object {key}");
}

fn load_vectors() -> Vectors {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors.json");
    let json = std::fs::read_to_string(path).expect("vectors.json from Lean");
    let agent = object_after(&json, "p_token_agent");
    let second = object_after(&json, "second_bind");
    let token_rest = find_key(agent, "token")
        .trim_start_matches(|c: char| c == ':' || c.is_whitespace());
    Vectors {
        register_tag: parse_u32(find_key(&json, "register_tag")) as u8,
        bind_tag: parse_u32(find_key(&json, "bind_tag")) as u8,
        account_len: parse_u32(find_key(&json, "account_len")) as usize,
        token_tag_offset: parse_u32(find_key(&json, "token_tag_offset")) as usize,
        token_offset: parse_u32(find_key(&json, "token_offset")) as usize,
        token_already_set: parse_u32(find_key(&json, "token_already_set")),
        p_token_steps: parse_string_array(find_key(agent, "steps")),
        p_token_asset: parse_u8_array(find_key(agent, "asset")),
        p_token_is_null: token_rest.starts_with("null"),
        expect_account: parse_u8_array(find_key(agent, "expect_account")),
        bind_steps: parse_string_array(find_key(second, "steps")),
        bind_asset: parse_u8_array(find_key(second, "asset")),
        bind_mint: parse_u8_array(find_key(second, "mint")),
        reject_second: find_key(second, "reject_second")
            .trim_start_matches(|c: char| c == ':' || c.is_whitespace())
            .starts_with("true"),
    }
}

struct Aligned {
    ptr: *mut u8,
    layout: std::alloc::Layout,
}

impl Aligned {
    fn from_bytes(bytes: &[u8]) -> Self {
        let layout = std::alloc::Layout::from_size_align(bytes.len().max(1), 8).unwrap();
        let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
        assert!(!ptr.is_null());
        unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), ptr, bytes.len()) };
        Self { ptr, layout }
    }

    fn as_mut_ptr(&mut self) -> *mut u8 {
        self.ptr
    }
}

impl Drop for Aligned {
    fn drop(&mut self) {
        unsafe { std::alloc::dealloc(self.ptr, self.layout) };
    }
}

fn input_buffer(account_data: &[u8], ix: &[u8]) -> Vec<u8> {
    let mut buf = Vec::new();
    buf.extend_from_slice(&1u64.to_le_bytes());
    let mut account = vec![0u8; STATIC_ACCOUNT_DATA + 8];
    account[0] = u8::MAX;
    account[2] = 1;
    account[40..72].copy_from_slice(&ID);
    account[80..88].copy_from_slice(&(account_data.len() as u64).to_le_bytes());
    account[ACCOUNT_HEADER..ACCOUNT_HEADER + account_data.len()].copy_from_slice(account_data);
    buf.extend_from_slice(&account);
    buf.extend(std::iter::repeat(0).take(account_data.len()));
    let pad = (8 - (buf.len() % 8)) % 8;
    buf.extend(std::iter::repeat(0).take(pad));
    buf.extend_from_slice(&(ix.len() as u64).to_le_bytes());
    buf.extend_from_slice(ix);
    buf.extend_from_slice(&ID);
    buf
}

fn invoke(account_data: &mut [u8], ix: &[u8]) -> Result<(), ProgramError> {
    let bytes = input_buffer(account_data, ix);
    let mut aligned = Aligned::from_bytes(&bytes);
    let mut accounts = [MaybeUninit::<AccountInfo>::uninit(); 1];
    let (program_id, count, data) =
        unsafe { deserialize::<1>(aligned.as_mut_ptr(), &mut accounts) };
    assert_eq!(count, 1);
    let infos = unsafe { std::slice::from_raw_parts(accounts.as_ptr() as *const AccountInfo, count) };
    let result = process_instruction(program_id, infos, data);
    if result.is_ok() {
        let written = unsafe { infos[0].borrow_data_unchecked() };
        account_data.copy_from_slice(&written[..account_data.len()]);
    }
    result
}

fn instruction(tag: u8, payload: &[u8]) -> Vec<u8> {
    let mut ix = Vec::with_capacity(1 + payload.len());
    ix.push(tag);
    ix.extend_from_slice(payload);
    ix
}

#[test]
fn shared_vectors_register_empty_token_and_reject_second_bind() {
    let v = load_vectors();
    assert_eq!(v.p_token_steps, vec!["register".to_string()]);
    assert!(v.p_token_is_null);
    assert!(v.reject_second);
    assert_eq!(v.expect_account.len(), v.account_len);
    assert_eq!(v.p_token_asset.len(), 32);
    assert_eq!(v.bind_asset.len(), 32);
    assert_eq!(v.bind_mint.len(), 32);
    assert_ne!(v.p_token_asset, v.bind_asset);

    let mut agent = vec![0u8; v.account_len];
    for step in &v.p_token_steps {
        match step.as_str() {
            "register" => {
                let ix = instruction(v.register_tag, &v.p_token_asset);
                invoke(&mut agent, &ix).expect("register p-token agent");
            }
            other => panic!("p-token vector must not {other}"),
        }
    }
    assert_eq!(agent, v.expect_account);
    assert_eq!(agent[v.token_tag_offset], 0);
    assert!(agent[v.token_offset..].iter().all(|b| *b == 0));

    let mut demo = vec![0u8; v.account_len];
    assert_eq!(
        v.bind_steps,
        vec![
            "register".to_string(),
            "bind".to_string(),
            "bind".to_string()
        ]
    );
    let register = instruction(v.register_tag, &v.bind_asset);
    let bind = instruction(v.bind_tag, &v.bind_mint);
    invoke(&mut demo, &register).expect("register bind demo");
    invoke(&mut demo, &bind).expect("first bind");
    let second = invoke(&mut demo, &bind);
    assert_eq!(second, Err(ProgramError::Custom(v.token_already_set)));

    println!("one p-token agent registered");
    println!("token field empty");
    println!("second bind rejected");
}

/// Bytes of the devnet deployment `Agy1j3o23rcW8JDcDt2ZJWXKSGLziukwK4Ch33eJ1iy7`,
/// as `src/lib.rs` held them before `build.rs` took over. A default build must
/// still produce them; a build with `P_AGENT_REGISTRY_ID` set must match it.
#[test]
fn build_rs_program_id_matches_base58() {
    const DEVNET_ID: [u8; 32] = [
        143, 246, 42, 220, 112, 135, 194, 100, 54, 128, 225, 69, 83, 59, 121, 226, 39, 246, 91,
        169, 79, 164, 111, 208, 47, 49, 166, 149, 188, 29, 233, 42,
    ];
    match option_env!("P_AGENT_REGISTRY_ID") {
        None => {
            assert_eq!(ID, DEVNET_ID);
            assert_eq!(p_agent_registry::ID_BASE58, "Agy1j3o23rcW8JDcDt2ZJWXKSGLziukwK4Ch33eJ1iy7");
        }
        Some(id) => assert_eq!(p_agent_registry::ID_BASE58, id.trim()),
    }
}
