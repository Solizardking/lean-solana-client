// The program in LiteSVM (Agave's runtime): cargo run --release --manifest-path tests/Cargo.toml -- build/<name>.so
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

fn main() {
    let so = std::env::args().nth(1).expect("usage: program-tests <program.so>");
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let user = Keypair::new();
    let counter = Address::new_unique();
    let start = u64::MAX - 10;
    svm.set_account(counter, Account { lamports: 1_000_000_000, data: start.to_le_bytes().to_vec(), owner: program,
        executable: false, rent_epoch: 0 }).unwrap();

    let mut send = |amt: u64, signs: bool| {
        let ix = Instruction { program_id: program, data: amt.to_le_bytes().to_vec(),
            accounts: vec![AccountMeta::new(counter, false), AccountMeta { pubkey: user.pubkey(), is_signer: signs,
                is_writable: false }] };
        let signers: Vec<&Keypair> = if signs { vec![&payer, &user] } else { vec![&payer] };
        let tx = Transaction::new(&signers, Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
        let ok = svm.send_transaction(tx).is_ok();
        svm.expire_blockhash();
        let count = u64::from_le_bytes(svm.get_account(&counter).unwrap().data[..8].try_into().unwrap());
        (ok, count)
    };
    let mut pass = true;
    let mut check = |name: &str, c: bool| { println!("{} {name}", if c { "ok  " } else { "FAIL" }); pass &= c; };
    check("adds 7", send(7, true) == (true, start + 7));
    check("refused without the user's signature", send(1, false) == (false, start + 7));
    check("refused on overflow", send(4, true) == (false, start + 7));
    check("adds up to the maximum", send(3, true) == (true, u64::MAX));
    std::process::exit(if pass { 0 } else { 1 });
}
