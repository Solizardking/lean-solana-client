// Devnet test: a memo sent by a SolanaOS kit program (templates/vault, op 3) through SPL Memo v2.
// Runs nothing on mainnet: the RPC is devnet unless you pass another, and it refuses mainnet URLs.
//
//   npm i @solana/web3.js@1
//   sos build && sos deploy devnet          # prints the deploy commands; you run them, with your own fresh wallet
//   node tests/devnet-memo.mjs <PROGRAM_ID> <KEYPAIR.json> ["memo text"] [rpc]
//
// It sends one transaction (fee ~5000 lamports, paid by KEYPAIR) and checks the logs show the memo program
// printing the memo, signed by KEYPAIR, invoked from PROGRAM_ID.
import { readFileSync } from 'fs';
import { Connection, Keypair, PublicKey, Transaction, TransactionInstruction, sendAndConfirmTransaction }
  from '@solana/web3.js';

const [programId, keyFile, text = 'gm from a SolanaOS kit program', rpc = 'https://api.devnet.solana.com'] =
  process.argv.slice(2);
if (!programId || !keyFile) { console.error('usage: node tests/devnet-memo.mjs <PROGRAM_ID> <KEYPAIR.json> [text] [rpc]'); process.exit(2); }
if (/mainnet/.test(rpc)) { console.error('refusing a mainnet RPC: this is a devnet test'); process.exit(2); }

const MEMO = new PublicKey('MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr');
const user = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(keyFile, 'utf8'))));
const program = new PublicKey(programId);
// accounts 0, 2, 3, 4, 6 are not read by op 3, but the program parses seven distinct accounts
const filler = () => ({ pubkey: Keypair.generate().publicKey, isSigner: false, isWritable: false });
const keys = [filler(), { pubkey: user.publicKey, isSigner: true, isWritable: true }, filler(), filler(), filler(),
  { pubkey: MEMO, isSigner: false, isWritable: false }, filler()];
const data = Buffer.concat([Buffer.from([3]), Buffer.from(text, 'utf8')]);
const conn = new Connection(rpc, 'confirmed');
const sig = await sendAndConfirmTransaction(conn,
  new Transaction().add(new TransactionInstruction({ programId: program, keys, data })), [user]);
const tx = await conn.getTransaction(sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 });
const logs = tx?.meta?.logMessages ?? [];
const ok = logs.some((l) => l.includes(`invoke [1]`) && l.includes(programId)) &&
  logs.some((l) => l.includes(`${MEMO.toBase58()} invoke [2]`)) &&
  logs.some((l) => l.endsWith(text)) && logs.some((l) => l.includes(user.publicKey.toBase58()));
console.log(logs.join('\n'));
console.log(`${ok ? 'ok  ' : 'FAIL'} devnet memo from ${programId}: https://explorer.solana.com/tx/${sig}?cluster=devnet`);
process.exit(ok ? 0 : 1);
