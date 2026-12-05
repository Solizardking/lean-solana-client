// Derived from lean-amm's tests/refprogs (Copyright 2026 MidTermDev and contributors, Apache-2.0).
// Modified by Musebook: memo (SPL Memo v2) and lamport payment (System program) cases.
//
// Runs build/vault.so in LiteSVM against the real SPL Token, SPL Memo v2 and System programs:
//     cargo run --release --manifest-path tests/Cargo.toml -- build/vault.so
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

const TOKEN: Address = solana_address::address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const MEMO: Address = solana_address::address!("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");
const SYSTEM: Address = solana_address::address!("11111111111111111111111111111111");

fn send(svm: &mut LiteSVM, payer: &Keypair, ix: Instruction, signers: &[&Keypair]) -> Option<Vec<String>> {
    let mut all: Vec<&Keypair> = vec![payer];
    all.extend_from_slice(signers);
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&all, msg, svm.latest_blockhash());
    let r = svm.send_transaction(tx);
    svm.expire_blockhash();
    match r {
        Ok(m) => Some(m.logs),
        Err(e) => {
            println!("  refused: {:?}", e.err);
            for l in e.meta.logs.iter().filter(|l| l.contains("failed") || l.contains("Memo") || l.contains("consumed")) { println!("    {l}"); }
            None
        }
    }
}

fn mint_data(decimals: u8) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[36..44].copy_from_slice(&1_000_000u64.to_le_bytes());
    d[44] = decimals;
    d[45] = 1;
    d
}
fn token_data(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

fn main() {
    let so = std::env::args().nth(1).unwrap_or_else(|| "build/vault.so".into());
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let (user, thief, state) = (Keypair::new(), Keypair::new(), Keypair::new());
    for k in [&user, &thief] { svm.airdrop(&k.pubkey(), 1_000_000_000).unwrap(); }
    svm.set_account(state.pubkey(), Account { lamports: 1_000_000_000, data: vec![0; 40], owner: program,
        executable: false, rent_epoch: 0 }).unwrap();
    let (auth, bump) = Address::find_program_address(&[b"vaul", state.pubkey().as_ref()], &program);
    let (mint, user_tok, thief_tok, vault_tok) =
        (Address::new_unique(), Address::new_unique(), Address::new_unique(), Address::new_unique());
    let acct = |data: Vec<u8>| Account { lamports: 1_000_000_000, data, owner: TOKEN, executable: false, rent_epoch: 0 };
    svm.set_account(mint, acct(mint_data(6))).unwrap();
    svm.set_account(user_tok, acct(token_data(&mint, &user.pubkey(), 1000))).unwrap();
    svm.set_account(thief_tok, acct(token_data(&mint, &thief.pubkey(), 0))).unwrap();
    svm.set_account(vault_tok, acct(token_data(&mint, &auth, 0))).unwrap();
    let ixp = |data: Vec<u8>, who: Address, who_signs: bool, who_tok: Address, state_signs: bool, prog: Address| Instruction {
        program_id: program,
        accounts: vec![AccountMeta { pubkey: state.pubkey(), is_signer: state_signs, is_writable: true },
                       AccountMeta { pubkey: who, is_signer: who_signs, is_writable: true },
                       AccountMeta::new(who_tok, false),
                       AccountMeta::new_readonly(mint, false), AccountMeta::new(vault_tok, false),
                       AccountMeta::new_readonly(prog, false), AccountMeta::new_readonly(auth, false)],
        data,
    };
    let ix = |data: Vec<u8>, who: Address, who_tok: Address, state_signs: bool| ixp(data, who, true, who_tok, state_signs, TOKEN);
    let op = |o: u8, amt: u64, dec: u8| { let mut d = vec![o]; d.extend_from_slice(&amt.to_le_bytes()); d.push(dec); d };
    let memo = |text: &[u8]| { let mut d = vec![3u8]; d.extend_from_slice(text); d };
    let amount = |svm: &LiteSVM, a: Address| u64::from_le_bytes(svm.get_account(&a).unwrap().data[64..72].try_into().unwrap());
    let lamports = |svm: &LiteSVM, a: Address| svm.get_account(&a).unwrap().lamports;
    let (u, x) = (user.pubkey(), thief.pubkey());
    let mut ok = true;
    let mut check = |name: &str, c: bool| { println!("{} {}", if c { "ok  " } else { "FAIL" }, name); ok &= c; };
    // SPL Token: transfer_checked, plain and PDA-signed (invoke_signed)
    check("token: init", send(&mut svm, &payer, ix(vec![0, bump], u, user_tok, true), &[&state, &user]).is_some());
    let d = svm.get_account(&state.pubkey()).unwrap().data;
    check("token: stores owner and bump", d[..32] == u.to_bytes() && d[32] == bump);
    check("token: second init refused", send(&mut svm, &payer, ix(vec![0, bump], x, thief_tok, true), &[&state, &thief]).is_none());
    check("token: deposit (CPI transfer_checked)", send(&mut svm, &payer, ix(op(1, 400, 6), u, user_tok, false), &[&user]).is_some());
    check("token: deposit moved exactly", amount(&svm, user_tok) == 600 && amount(&svm, vault_tok) == 400);
    check("token: withdraw by another signer refused", send(&mut svm, &payer, ix(op(2, 100, 6), x, thief_tok, false), &[&thief]).is_none());
    check("token: withdraw by the owner (PDA-signed CPI)", send(&mut svm, &payer, ix(op(2, 150, 6), u, user_tok, false), &[&user]).is_some());
    check("token: withdraw moved exactly", amount(&svm, user_tok) == 750 && amount(&svm, vault_tok) == 250);
    check("token: wrong decimals refused", send(&mut svm, &payer, ix(op(2, 10, 9), u, user_tok, false), &[&user]).is_none());
    check("token: overdraw refused", send(&mut svm, &payer, ix(op(2, 251, 6), u, user_tok, false), &[&user]).is_none());
    check("unknown instruction refused", send(&mut svm, &payer, ix(op(7, 1, 6), u, user_tok, false), &[&user]).is_none());
    // SPL Memo v2
    let before = svm.get_account(&state.pubkey()).unwrap();
    let logs = send(&mut svm, &payer, ixp(memo(b"gm from a Musebook kit program"), u, true, user_tok, false, MEMO), &[&user]);
    check("memo: sent (CPI to SPL Memo v2)", logs.is_some());
    let logs = logs.unwrap_or_default();
    check("memo: logged by the memo program", logs.iter().any(|l| l.contains("Memo (len 30)"))
        && logs.iter().any(|l| l.ends_with("gm from a Musebook kit program")));
    check("memo: no account written", svm.get_account(&state.pubkey()).unwrap() == before
        && amount(&svm, user_tok) == 750);
    check("memo: invalid UTF-8 refused", send(&mut svm, &payer, ixp(memo(&[0xff, 0xfe, 0x41]), u, true, user_tok, false, MEMO), &[&user]).is_none());
    check("memo: unsigned user refused", send(&mut svm, &payer, ixp(memo(b"hi"), u, false, user_tok, false, MEMO), &[]).is_none());
    check("memo: wrong program refused", send(&mut svm, &payer, ixp(memo(b"hi"), u, true, user_tok, false, TOKEN), &[&user]).is_none());
    // System transfer
    let (s0, u0) = (lamports(&svm, state.pubkey()), lamports(&svm, u));
    check("system: pay 12345 lamports (CPI transfer)", send(&mut svm, &payer, ixp(op(4, 12345, 0), u, true, user_tok, false, SYSTEM), &[&user]).is_some());
    check("system: moved exactly", lamports(&svm, state.pubkey()) == s0 + 12345 && lamports(&svm, u) == u0 - 12345);
    check("system: overdraw refused", send(&mut svm, &payer, ixp(op(4, 10_000_000_000, 0), u, true, user_tok, false, SYSTEM), &[&user]).is_none());
    check("system: wrong program refused", send(&mut svm, &payer, ixp(op(4, 1, 0), u, true, user_tok, false, TOKEN), &[&user]).is_none());
    check("system: unsigned user refused", send(&mut svm, &payer, ixp(op(4, 1, 0), u, false, user_tok, false, SYSTEM), &[]).is_none());
    std::process::exit(if ok { 0 } else { 1 });
}
