# p-token PoC — SPL Token semantics (Pinocchio) proved in Lean (2026-12-01)

Dev ask (2026-12-01 16:11 EST): "Let's make our lean model compile to
p token that we can prove not replacing pinnochio" — a Lean model of
p-token (Anza's Pinocchio rewrite of SPL Token, SIMD-0266) whose
instruction semantics are proved, with Pinocchio left exactly as it is.

Positioning, stated plainly: p-token is LIVE on mainnet at the same
program id as SPL Token (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`),
byte-compatible in instruction set and account layouts. This PoC does
not replace p-token or Pinocchio — it gives the program's semantics a
kernel-checked specification in the repo's PoC style.

## What was built

Branch `poc-ptoken` in a dedicated worktree `~/workspace/lean-ptoken-wt`
(off master 415781b). Committed locally; NOT pushed.

- `Poc/PToken.lean` — 1,873 lines. State: `Mint` (supply, decimals,
  mint/freeze authorities as `Option Key`, native flag, initialized,
  lamports + rent-exempt reserve), `Account` (mint, owner, amount,
  delegate `Option (Key × Nat)` allowance pair, close authority,
  frozen, initialized, lamports + reserve), and a wallet lamport
  ledger. Executable instructions, all `Option State` with failure =
  `none` (state unchanged): `initializeMint`, `initializeAccount`,
  `transfer`, `transferChecked`, `mintTo`, `mintToChecked`, `burn`,
  `approve`, `revoke`, `setMintAuthority`, `setAccountAuthority`,
  `freezeAccount`, `thawAccount`, `closeAccount`, and the three
  p-token additions: `batch` (list of `Instr` via `exec`, atomic;
  no batch constructor inside `Instr`, so batches cannot nest),
  `withdrawExcessLamports` (account + mint forms), `unwrapLamports`
  (native mints only). Demo driver `Poc.PToken.demoMain`.
- `Poc/PTokenExe.lean` — thin exe root (AttestationsExe pattern).
- `lakefile.lean` — appended `lean_exe «poc-ptoken»` after poc-swap;
  no existing entry touched.
- `poc/web/ptoken.html` — PoC page staged (rwa.html /
  attestations.html structure: honesty banner, instruction-set and
  additions panels, Anza CU reference table, theorem table with
  PROVED / NOT MODELED tags, the real demo transcript verbatim) +
  a card in `poc/web/index.html`. NOT deployed — the gateway bundle
  patch happens in the main chat after verification.

Semantics modeled faithfully: transfer requires owner-or-delegate
authorization, sufficient funds, non-frozen source AND destination,
same mint; the delegate allowance decreases by exactly the amount
and is cleared at zero (SPL's rule); the debit lands before the
credit, so self-transfers net to zero. mintTo is mint-authority-only
into an unfrozen account; burn is owner/delegate and drops supply in
lockstep; checked variants verify decimals; freeze/thaw require the
mint's freeze authority; closeAccount requires zero balance and the
owner or close authority, removes the account, and pays its lamports
to the destination wallet; setAuthority can renounce a mint
authority to `none`, after which no signer can ever satisfy the
check again. withdrawExcessLamports leaves exactly the rent-exempt
reserve and pays the excess to the owner's (account form) or the
mint authority's (mint form) wallet; unwrapLamports drops amount,
supply, and account lamports by the same amount and credits the
owner's wallet, reserve preserved.

## Theorems — 48, all kernel-checked, zero sorry

Instruction-level (39): `transfer_mints`, `transfer_sumMint`,
`transfer_unauthorized`, `transfer_delegate_overspend`,
`transfer_delegate_allowance`, `transfer_delegate_cleared`,
`transfer_amounts`, `transfer_frozen_src`, `transfer_frozen_dst`,
`transferChecked_decimals`, `mintTo_supply`, `mintTo_no_authority`,
`mintTo_unauthorized`, `mintTo_frozen`, `mintToChecked_decimals`,
`burn_supply`, `burn_frozen`, `approve_mints`, `revoke_mints`,
`approve_delegate`, `revoke_delegate`, `setMintAuthority_supply`,
`renounce_mintTo`, `freeze_mints`, `thaw_mints`,
`freeze_unauthorized`, `freeze_facts`, `thaw_facts`, `close_mints`,
`close_nonzero`, `close_unauthorized`, `close_facts`,
`withdrawExcessAccount_facts`, `unwrapLamports_facts`,
`unwrapLamports_not_native`, `batch_nil`, `batch_cons_success`,
`batch_fail_first`, `batch_fail_rest`.

Helpers (9): `findMint_id`, `findAccount_id`, `findMint_updateMint`,
`findAccount_updateAccount`, `findMint_updateMint_of`,
`findAccount_updateAccount_of`, `findAccount_updateAccount_ne`,
`walletOf_creditWallet`, `sumMint_updateAccount`.

Against the brief: (a) transfer preserves supply and the per-mint
balance sum — `transfer_mints` + `transfer_sumMint`; (b) mintTo is
the only supply changer — per-instruction mint-table preservation
lemmas for transfer/approve/revoke/freeze/thaw/close,
`setMintAuthority_supply` for authority changes, and
`mintTo_supply` for the exact increase; (c) `burn_supply` exact
decrease; (d) unauthorized / delegate-overspend / exact-allowance /
cleared-at-zero — the four transfer_delegate/unauthorized theorems;
(e) frozen failures for transfer (both sides), mintTo, burn, plus
`freeze_unauthorized`; (f) both checked-decimals theorems;
(g) `close_nonzero`, `close_unauthorized`, `close_facts` (exact
lamport payout); (h) batch atomicity — `batch_fail_first` +
`batch_fail_rest` (any depth), `batch_cons_success` (sequential
composition), `batch_nil`; (i) `mintTo_no_authority` +
`renounce_mintTo` (renunciation is forever, for all signers,
destinations, amounts).

## Verification (run in the worktree, 2026-12-01)

- `lake build` — full build green (26 jobs); `lake build poc-ptoken`
  green. Only warnings are deprecation notices for `if_pos`/`if_neg`
  (house style, same as DarkPool) and one unused-variable linter note.
- `grep -c "sorry|admit|native_decide" Poc/PToken.lean` → **0**.
- Demo: `./.lake/build/bin/poc-ptoken` → **54/54 checks passed,
  RESULT: PASS, exit 0**. Scenario: two mints (plain dec-6, native
  dec-9), four accounts; minting, plain + checked transfers, a 200
  delegate allowance spent 150 + 50 and cleared exactly, freeze/thaw
  gating (incl. frozen transfer/mintTo/burn rejects), a 100 burn
  (supply 1000 → 900), a landing two-instruction batch and an
  atomically aborting one, empty-batch identity, a net-zero
  self-transfer, excess-lamports withdrawal (10,000 → 890 reserve,
  wallet +9,110), unwrap of 2,000 native (wallet +2,000), mint +
  freeze authority renunciation (mintTo/freeze impossible after),
  and a close paying Carol her account's 2,000 lamports. Every check
  evaluates the model; no hard-coded PASS.

## HONEST LIMITS

- **Specification-level proof.** The theorems prove the Lean
  model's semantics. They are not a proof about Anza's deployed
  Rust/Pinocchio binary; refinement to sBPF via the lean-svm
  certified-compiler bridge is the path, not a done step.
- **Token-2022 is out of scope.** Only the core SPL Token / p-token
  instruction set is modeled — no extensions (transfer fees, hooks,
  confidential transfers, permanent delegate, …).
- **Single-key authorization.** SPL multisig signer sets are
  modeled as the single-key abstraction used across this repo's
  PoCs: one signer key per instruction, equality-checked against
  the stored authority. Signature cryptography (ed25519) is out of
  scope, as everywhere in this repo.
- **Lamport destinations.** `closeAccount` pays an explicit
  destination wallet key (as on-chain). For the two new
  instructions the model pays the owner's wallet (account forms)
  or the authority's wallet (mint form), where on-chain the
  destination is an instruction account; the model's wallet ledger
  stands in for it, named by owner/authority.
- **Rent is data, not computed.** `rentExempt` is a per-record
  field set at initialization; the model does not compute Solana's
  rent schedule. `initializeMint`/`initializeAccount` initialize a
  pre-existing uninitialized record in place or create one — account
  allocation itself is not modeled.
- **No compute meter.** The CU figures (transfer 76 vs 4,645;
  transferChecked 105 vs 6,200; mintTo 119 vs 4,538) are Anza's
  published numbers, cited for context — not measured by us.
- **One statement note.** `mintTo_unauthorized` is stated as
  `mm.mintAuthority ≠ some signer`, which covers both the
  wrong-signer and renounced cases; the dedicated
  `mintTo_no_authority` + `renounce_mintTo` pair states the
  renounced case in its strongest form (all signers, destinations,
  amounts).

## Open

- Page staged at `poc/web/ptoken.html`; deploy (gateway bundle
  patch to clawdcompute.us/lean/poc/) happens in the main chat
  after verification — not done here.
- Branch `poc-ptoken` committed locally, not pushed — the dev's
  call, like poc-darkpool / poc-attestations / poc-rwa-equities.
