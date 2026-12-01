/-!
# Poc.PToken — p-token (SIMD-0266) instruction semantics, proved in Lean

A pure-Lean 4 model of **p-token**: Anza's rewrite of the SPL Token
program in the Pinocchio framework, live on mainnet at the **same**
program id as SPL Token (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`),
byte-for-byte compatible in instruction set and account layouts, and
adding three instructions SPL Token does not have: `batch`
(discriminator 255), `withdraw_excess_lamports`, and
`unwrap_lamports`. (Facts: solana.com/upgrades/p-token, SIMD-0266,
read 2026-12-01.)

**Positioning — read this first.** This file PROVES p-token's
instruction semantics: the rules are executable functions here, and
the safety claims are kernel-checked theorems (zero proof gaps, zero
native-code evaluation shortcuts). Pinocchio is the implementation
framework and stays exactly as it is — nothing here replaces
Pinocchio or p-token. What this gives the deployed program is a
machine-checked specification of what its instructions must do, of
exactly the kind the lean-svm certified-compiler bridge
(`PercolatorEndToEnd`, lean-svm 2026-12-01) is built to connect to
sBPF. That refinement step is future work, not a claim of this file
— see the honest boundaries at the bottom.

## The model

* A `Mint`: supply, decimals, optional mint / freeze authorities,
  an `isNative` flag (the wrapped-SOL mint), an initialized flag,
  and a lamport balance with its rent-exempt reserve — lamports are
  modeled because two of the three new instructions move them.
* A token `Account`: its mint, owner, amount, an optional delegate
  (key × remaining allowance), an optional close authority, a
  frozen flag, an initialized flag, lamports + rent-exempt reserve.
* A `State`: lists of mints and accounts (ids unique in any state
  built by the initialize instructions, which reject duplicates)
  plus a wallet lamport ledger (`Key → lamports`) that receives the
  lamports the new instructions pay out.
* Every instruction is a total function `State → Option State`;
  failure is `none`, and because the model is pure, a failed
  instruction produces **no** successor state at all — there is no
  partial application to roll back. `batch` atomicity (below) is
  this fact, stated as theorems.

## Semantics, as modeled (SPL Token / p-token rules)

* `transfer` — owner-or-delegate authorization, sufficient funds,
  source AND destination unfrozen, same mint. A delegate spend
  decreases the allowance by exactly the amount, and the delegate
  is **cleared when the allowance hits zero** (SPL's rule). An
  owner-signed transfer leaves the delegate untouched. A transfer
  from an account to itself debits then credits the same account
  and nets to zero, as on-chain.
* `transferChecked` / `mintToChecked` — as the base instruction,
  plus the instruction's decimals must equal the mint's decimals.
* `mintTo` — only the mint authority, only to an unfrozen account
  of that mint; supply grows by exactly the amount.
* `burn` — owner-or-delegate (same delegate-spend rule as
  transfer), unfrozen; amount and supply drop by exactly the
  amount.
* `approve` / `revoke` — owner only, unfrozen account; approve
  sets delegate + allowance, revoke clears the delegate.
* `setAuthority` — mint kinds (`mintTokens`, `freezeAccount`) are
  signed by the current authority of that kind; account kinds are
  `accountOwner` (owner-signed, new owner cannot be renounced to
  none — an owner is a key, not an option) and `closeAccount`
  (owner- or close-authority-signed, sets/clears the close
  authority). Setting a mint authority to `none` **renounces** it:
  a renounced mint authority makes `mintTo` impossible forever
  (proved, `mintTo_no_authority` + `renounce_mintTo`).
* `freezeAccount` / `thawAccount` — only the mint's freeze
  authority, only on accounts of that mint.
* `closeAccount` — balance must be zero; owner- or
  close-authority-signed; the account is removed and its lamports
  are paid to a destination wallet.
* `batch` — a list of instructions executed as one: either every
  sub-instruction succeeds and the result is their sequential
  composition, or the batch is `none` — no intermediate state
  exists (proved, `batch_cons_*`). Nested batches are not modeled
  (the `Instr` type has no batch constructor).
* `withdrawExcessLamports` — pays an account's lamports above its
  rent-exempt reserve to the owner's wallet (owner-signed); the
  mint form is mint-authority-signed and pays the mint authority's
  wallet.
* `unwrapLamports` — the wrapped-SOL instruction: on an account
  of a native mint, owner-signed, `amount` lamports leave the
  account for the owner's wallet and the token amount **and the
  mint supply** drop by the same `amount` (for a native account,
  lamports above the reserve ARE the token balance).

## Honest boundaries — what is NOT here

* **Specification-level proof, not a binary proof.** The theorems
  are about this Lean model. They do not prove anything about
  Anza's deployed Rust/Pinocchio binary; refinement to sBPF via
  the lean-svm certified compiler bridge is the path, not a done
  step.
* **Core instruction set only.** Token-2022 extensions (transfer
  fees, confidential transfers, permanent delegate, …) are out of
  scope — p-token's core set, like SPL Token's.
* **Single-key authorization.** SPL multisig signer sets are
  modeled as the single-key abstraction the other PoCs use: an
  instruction carries one signer key, and authority checks are
  equality against the stored key. Signature cryptography
  (ed25519) is out of scope, as everywhere in this repo.
* **Fixed withdraw/unwrap destination.** `closeAccount` pays
  lamports to an explicit destination wallet key (as on-chain);
  `withdrawExcessLamports` / `unwrapLamports` pay the owner's
  wallet, where on-chain the destination is an instruction
  account — the model's wallet ledger is the destination account,
  named by owner for the two new instructions. The mint form of
  the excess withdrawal is modeled as mint-authority-signed.
* **CU figures are Anza's, not ours.** The published comparisons
  (transfer 76 CU vs SPL Token's 4,645; transferChecked 105 vs
  6,200; mintTo 119 vs 4,538) are cited in the report, not measured
  by this model, which has no compute meter.
-/

namespace Poc.PToken

/-- A public key, as a `Nat` id (this repo's convention). -/
abbrev Key := Nat

/-! ## State: mints, accounts, the wallet lamport ledger -/

/-- A mint: the SPL Token mint account, plus the lamport fields
    the p-token lamport instructions act on. `supply` counts base
    units; `mintAuthority` / `freezeAuthority` are `none` once
    renounced (or never set). -/
structure Mint where
  id : Nat
  supply : Nat
  decimals : Nat
  mintAuthority : Option Key
  freezeAuthority : Option Key
  isNative : Bool
  initialized : Bool
  lamports : Nat
  rentExempt : Nat
deriving DecidableEq, Repr

/-- A token account: the SPL Token account layout's fields, plus
    lamports. `delegate` is the delegate key paired with its
    remaining allowance; SPL clears it when the allowance reaches
    zero, and so does this model. -/
structure Account where
  id : Nat
  mint : Nat
  owner : Key
  amount : Nat
  delegate : Option (Key × Nat)
  closeAuthority : Option Key
  frozen : Bool
  initialized : Bool
  lamports : Nat
  rentExempt : Nat
deriving DecidableEq, Repr

/-- The whole ledger: mints, token accounts, and a wallet lamport
    ledger (lamports held by plain wallets — the destination of
    `closeAccount`, `withdrawExcessLamports`, `unwrapLamports`). -/
structure State where
  mints : List Mint
  accounts : List Account
  lamports : List (Key × Nat)
deriving DecidableEq, Repr

/-- The empty state. -/
def emptyState : State := ⟨[], [], []⟩

/-! ## Lookup / update helpers (the `Poc.DarkPool` list pattern) -/

/-- Look a mint up by id (first match — ids are unique in any
    state built by `initializeMint`, which rejects re-use). -/
def findMint : List Mint → Nat → Option Mint
  | [], _ => none
  | m :: ms, id => if m.id = id then some m else findMint ms id

/-- Look an account up by id (first match). -/
def findAccount : List Account → Nat → Option Account
  | [], _ => none
  | a :: as, id => if a.id = id then some a else findAccount as id

theorem findMint_id : ∀ {ms : List Mint} {id : Nat} {m : Mint},
    findMint ms id = some m → m.id = id := by
  intro ms
  induction ms with
  | nil => intro id m h; simp [findMint] at h
  | cons x xs ih =>
      intro id m h
      simp only [findMint] at h
      by_cases hx : x.id = id
      · rw [if_pos hx] at h
        simp only [Option.some.injEq] at h
        rw [← h]; exact hx
      · rw [if_neg hx] at h
        exact ih h

theorem findAccount_id : ∀ {as : List Account} {id : Nat}
    {a : Account}, findAccount as id = some a → a.id = id := by
  intro as
  induction as with
  | nil => intro id a h; simp [findAccount] at h
  | cons x xs ih =>
      intro id a h
      simp only [findAccount] at h
      by_cases hx : x.id = id
      · rw [if_pos hx] at h
        simp only [Option.some.injEq] at h
        rw [← h]; exact hx
      · rw [if_neg hx] at h
        exact ih h

/-- Replace the first mint with the given id. -/
def updateMint : List Mint → Mint → List Mint
  | [], _ => []
  | m :: ms, m' => if m.id = m'.id then m' :: ms else m :: updateMint ms m'

/-- Replace the first account with the given id. -/
def updateAccount : List Account → Account → List Account
  | [], _ => []
  | a :: as, a' => if a.id = a'.id then a' :: as else a :: updateAccount as a'

/-- Remove the first account with the given id. -/
def removeAccount : List Account → Nat → List Account
  | [], _ => []
  | a :: as, id => if a.id = id then as else a :: removeAccount as id

theorem findMint_updateMint : ∀ {ms : List Mint} {m' m : Mint},
    findMint ms m'.id = some m →
    findMint (updateMint ms m') m'.id = some m' := by
  intro ms
  induction ms with
  | nil => intro m' m h; simp [findMint] at h
  | cons x xs ih =>
      intro m' m h
      simp only [findMint] at h
      by_cases hx : x.id = m'.id
      · rw [if_pos hx] at h
        simp only [updateMint, hx, if_true, findMint, if_true]
      · rw [if_neg hx] at h
        simp only [updateMint, hx, if_false, findMint]
        exact ih h

theorem findAccount_updateAccount : ∀ {as : List Account}
    {a' a : Account},
    findAccount as a'.id = some a →
    findAccount (updateAccount as a') a'.id = some a' := by
  intro as
  induction as with
  | nil => intro a' a h; simp [findAccount] at h
  | cons x xs ih =>
      intro a' a h
      simp only [findAccount] at h
      by_cases hx : x.id = a'.id
      · rw [if_pos hx] at h
        simp only [updateAccount, hx, if_true, findAccount, if_true]
      · rw [if_neg hx] at h
        simp only [updateAccount, hx, if_false, findAccount]
        exact ih h

/-- Corollary of `findMint_updateMint`: look the updated mint up
    by the original lookup key. -/
theorem findMint_updateMint_of {ms : List Mint} {m m' : Mint}
    {id : Nat} (h : findMint ms id = some m) (hid : m'.id = m.id) :
    findMint (updateMint ms m') id = some m' := by
  have hid2 : m.id = id := findMint_id h
  subst hid2
  rw [← hid]
  exact findMint_updateMint (by rw [← hid] at h; exact h)

/-- Corollary of `findAccount_updateAccount`: look the updated
    account up by the original lookup key. -/
theorem findAccount_updateAccount_of {as : List Account}
    {a a' : Account} {id : Nat} (h : findAccount as id = some a)
    (hid : a'.id = a.id) :
    findAccount (updateAccount as a') id = some a' := by
  have hid2 : a.id = id := findAccount_id h
  subst hid2
  rw [← hid]
  exact findAccount_updateAccount (by rw [← hid] at h; exact h)

/-- Updating a *different* account leaves a lookup untouched. -/
theorem findAccount_updateAccount_ne : ∀ {as : List Account}
    {a' : Account} {id : Nat}, id ≠ a'.id →
    findAccount (updateAccount as a') id = findAccount as id := by
  intro as
  induction as with
  | nil => intro a' id h; simp [updateAccount, findAccount]
  | cons x xs ih =>
      intro a' id h
      by_cases hx : x.id = a'.id
      · have hne : a'.id ≠ id := fun hh => h hh.symm
        have hxi : x.id ≠ id := by rw [hx]; exact hne
        simp [updateAccount, findAccount, hx, hne, hxi]
      · by_cases hxi : x.id = id
        · simp [updateAccount, findAccount, hx, hxi, h]
        · simp [updateAccount, findAccount, hx, hxi, ih h]

/-- Lamports held by wallet `u` in the wallet ledger (0 if
    absent). -/
def walletOf : List (Key × Nat) → Key → Nat
  | [], _ => 0
  | (k, v) :: t, u => if k = u then v else walletOf t u

/-- Credit `n` lamports to wallet `u` (insert if absent). -/
def creditWallet : List (Key × Nat) → Key → Nat → List (Key × Nat)
  | [], u, n => [(u, n)]
  | (k, v) :: t, u, n =>
      if k = u then (k, v + n) :: t else (k, v) :: creditWallet t u n

theorem walletOf_creditWallet : ∀ (l : List (Key × Nat))
    (u n : Nat), walletOf (creditWallet l u n) u = walletOf l u + n := by
  intro l
  induction l with
  | nil => intro u n; simp [creditWallet, walletOf]
  | cons kv t ih =>
      intro u n
      obtain ⟨k, v⟩ := kv
      by_cases hku : k = u
      · simp [creditWallet, walletOf, hku]
      · simp [creditWallet, walletOf, hku, ih]

/-! ## Balance sums over a mint -/

/-- One account's contribution to a mint's total: its amount if
    it belongs to the mint, else 0. -/
def contrib (a : Account) (m : Nat) : Nat :=
  if a.mint = m then a.amount else 0

/-- The contribution of whichever account has id `id` (0 if
    none). -/
def contribOf (as : List Account) (id m : Nat) : Nat :=
  match findAccount as id with
  | some a => contrib a m
  | none => 0

/-- Sum of the balances of all accounts of mint `m`. -/
def sumMint : List Account → Nat → Nat
  | [], _ => 0
  | a :: as, m => contrib a m + sumMint as m

/-- **Helper (the workhorse).** Updating an account that is
    actually in the list moves the mint sum by exactly that
    account's contribution change — stated additively so no
    truncated subtraction appears:
    `newSum + oldContribution = oldSum + newContribution`. -/
theorem sumMint_updateAccount : ∀ (as : List Account)
    (a' : Account) (m : Nat),
    (∃ a, findAccount as a'.id = some a) →
    sumMint (updateAccount as a') m + contribOf as a'.id m
      = sumMint as m + contrib a' m := by
  intro as
  induction as with
  | nil =>
      intro a' m h
      obtain ⟨a, ha⟩ := h
      simp [findAccount] at ha
  | cons x xs ih =>
      intro a' m h
      by_cases hx : x.id = a'.id
      · have hco : contribOf (x :: xs) a'.id m = contrib x m := by
          simp [contribOf, findAccount, hx]
        simp only [updateAccount, hx, if_true, sumMint]
        rw [hco]
        omega
      · have hco : contribOf (x :: xs) a'.id m
            = contribOf xs a'.id m := by
          simp [contribOf, findAccount, hx]
        have hex : ∃ a, findAccount xs a'.id = some a := by
          obtain ⟨a, ha⟩ := h
          simp [findAccount, hx] at ha
          exact ⟨a, ha⟩
        simp only [updateAccount, hx, if_false, sumMint]
        rw [hco]
        have hih := ih a' m hex
        omega

/-! ## Authorization -/

/-- SPL's spend authorization: the signer is the account owner,
    or the delegate spending within its remaining allowance. -/
def authorized (a : Account) (signer amount : Nat) : Bool :=
  decide (signer = a.owner) ||
    match a.delegate with
    | some (d, allowance) =>
        decide (signer = d) && decide (amount ≤ allowance)
    | none => false

/-- The delegate after a spend of `amount` signed by `signer`:
    untouched if the owner signed; decreased by exactly `amount`
    if the delegate signed, and **cleared at zero** (SPL's rule). -/
def afterSpend (a : Account) (signer amount : Nat) :
    Option (Key × Nat) :=
  if signer = a.owner then a.delegate
  else
    match a.delegate with
    | some (d, allowance) =>
        if allowance ≤ amount then none
        else some (d, allowance - amount)
    | none => none

/-! ## Initialize -/

/-- Initialize a mint (SPL `InitializeMint`): supply starts at 0.
    Fails if the id is already an initialized mint; initializes an
    existing uninitialized record in place. -/
def initializeMint (st : State) (id decimals : Nat)
    (mintAuth freezeAuth : Option Key) (isNative : Bool)
    (lamports rentExempt : Nat) : Option State :=
  match findMint st.mints id with
  | some m =>
      if m.initialized then none
      else
        let m' := { m with decimals := decimals, mintAuthority := mintAuth, freezeAuthority := freezeAuth, isNative := isNative, supply := 0, initialized := true, lamports := lamports, rentExempt := rentExempt }
        some { st with mints := updateMint st.mints m' }
  | none =>
      some { st with mints :=
        ⟨id, 0, decimals, mintAuth, freezeAuth, isNative, true,
          lamports, rentExempt⟩ :: st.mints }

/-- Initialize a token account (SPL `InitializeAccount`): the
    mint must exist and be initialized; balance starts at 0. -/
def initializeAccount (st : State) (id mintId owner : Nat)
    (lamports rentExempt : Nat) : Option State :=
  match findMint st.mints mintId with
  | some m =>
      if m.initialized then
        match findAccount st.accounts id with
        | some a =>
            if a.initialized then none
            else
              let a' := { a with mint := mintId, owner := owner, amount := 0, delegate := none, closeAuthority := none, frozen := false, initialized := true, lamports := lamports, rentExempt := rentExempt }
              some { st with accounts := updateAccount st.accounts a' }
        | none =>
            some { st with accounts :=
              ⟨id, mintId, owner, 0, none, none, false, true,
                lamports, rentExempt⟩ :: st.accounts }
      else none
  | none => none

/-! ## Transfer -/

/-- Debit an account by `amount`: the balance drops and the
    delegate allowance is spent per `afterSpend`. -/
def debit (a : Account) (signer amount : Nat) : Account :=
  { a with amount := a.amount - amount, delegate := afterSpend a signer amount }

/-- Credit an account by `amount`: the balance rises. -/
def credit (a : Account) (amount : Nat) : Account :=
  { a with amount := a.amount + amount }

/-- Transfer `amount` from account `srcId` to account `dstId`,
    signed by `signer` (SPL `Transfer`). Requires: same mint,
    neither account frozen, sufficient funds, owner-or-delegate
    authorization. The debit lands before the credit is computed,
    so a self-transfer nets to zero, as on-chain. -/
def transfer (st : State) (srcId dstId signer amount : Nat) :
    Option State :=
  match findAccount st.accounts srcId,
      findAccount st.accounts dstId with
  | some src, some dst =>
      if decide (src.mint = dst.mint) && !src.frozen && !dst.frozen &&
          decide (amount ≤ src.amount) &&
          authorized src signer amount then
        let src' := debit src signer amount
        let dstBase := if dstId = srcId then src' else dst
        let dst' := credit dstBase amount
        some { st with accounts :=
          updateAccount (updateAccount st.accounts src') dst' }
      else none
  | _, _ => none

/-- **Theorem (a1).** A transfer never touches the mint table —
    in particular it preserves every mint's supply. -/
theorem transfer_mints {st st' : State} {srcId dstId signer amount : Nat}
    (h : transfer st srcId dstId signer amount = some st') :
    st'.mints = st.mints := by
  unfold transfer at h
  split at h
  · next sVal dVal _ _ =>
    split at h
    · have h2 := Option.some.inj h
      subst h2
      rfl
    · simp at h
  · simp at h

/-- **Theorem (a2).** A transfer preserves the sum of all account
    balances of every mint: the debit and the credit are the same
    amount of the same mint (a self-transfer nets to zero). -/
theorem transfer_sumMint {st st' : State}
    {srcId dstId signer amount : Nat}
    (h : transfer st srcId dstId signer amount = some st') (m : Nat) :
    sumMint st'.accounts m = sumMint st.accounts m := by
  unfold transfer at h
  split at h
  · next sVal dVal hsrcE hdstE =>
    split at h
    · next hcond =>
      have h2 := Option.some.inj h
      subst h2
      show sumMint (updateAccount (updateAccount st.accounts
        (debit sVal signer amount))
        (credit (if dstId = srcId then debit sVal signer amount
          else dVal) amount)) m = sumMint st.accounts m
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨hmint, -⟩, -⟩, hle⟩, -⟩ := hcond
      have hidS : sVal.id = srcId := findAccount_id hsrcE
      have hidD : dVal.id = dstId := findAccount_id hdstE
      -- Step 1: the debit.
      have hfind1 : findAccount st.accounts
          (debit sVal signer amount).id = some sVal := by
        show findAccount st.accounts sVal.id = some sVal
        rw [hidS]; exact hsrcE
      have hex1 : ∃ a, findAccount st.accounts
          (debit sVal signer amount).id = some a := ⟨sVal, hfind1⟩
      have eq1 := sumMint_updateAccount st.accounts
        (debit sVal signer amount) m hex1
      have hco1 : contribOf st.accounts
          (debit sVal signer amount).id m = contrib sVal m := by
        unfold contribOf
        rw [hfind1]
      rw [hco1] at eq1
      by_cases hself : dstId = srcId
      · -- Self-transfer: the credit is computed off the debited
        -- account, restoring the amount exactly.
        rw [if_pos hself]
        have hfind2 : findAccount
            (updateAccount st.accounts (debit sVal signer amount))
            (credit (debit sVal signer amount) amount).id
            = some (debit sVal signer amount) := by
          show findAccount
            (updateAccount st.accounts (debit sVal signer amount))
            (debit sVal signer amount).id
            = some (debit sVal signer amount)
          exact findAccount_updateAccount hfind1
        have hex2 : ∃ a, findAccount
            (updateAccount st.accounts (debit sVal signer amount))
            (credit (debit sVal signer amount) amount).id = some a :=
          ⟨debit sVal signer amount, hfind2⟩
        have eq2 := sumMint_updateAccount
          (updateAccount st.accounts (debit sVal signer amount))
          (credit (debit sVal signer amount) amount) m hex2
        have hco2 : contribOf
            (updateAccount st.accounts (debit sVal signer amount))
            (credit (debit sVal signer amount) amount).id m
            = contrib (debit sVal signer amount) m := by
          unfold contribOf
          rw [hfind2]
        rw [hco2] at eq2
        by_cases hm : sVal.mint = m
        · have hs : contrib sVal m = sVal.amount := by
            simp [contrib, hm]
          have hd : contrib (debit sVal signer amount) m
              = sVal.amount - amount := by
            simp [contrib, debit, hm]
          have hc : contrib (credit (debit sVal signer amount)
              amount) m = (sVal.amount - amount) + amount := by
            simp [contrib, credit, debit, hm]
          omega
        · have hs : contrib sVal m = 0 := by simp [contrib, hm]
          have hd : contrib (debit sVal signer amount) m = 0 := by
            simp [contrib, debit, hm]
          have hc : contrib (credit (debit sVal signer amount)
              amount) m = 0 := by
            simp [contrib, credit, debit, hm]
          omega
      · -- Distinct accounts: debit and credit cancel in the sum.
        rw [if_neg hself]
        have hfind2 : findAccount
            (updateAccount st.accounts (debit sVal signer amount))
            (credit dVal amount).id = some dVal := by
          show findAccount
            (updateAccount st.accounts (debit sVal signer amount))
            dVal.id = some dVal
          rw [hidD, findAccount_updateAccount_ne
            (show dstId ≠ (debit sVal signer amount).id by
              show dstId ≠ sVal.id
              rw [hidS]; exact hself)]
          exact hdstE
        have hex2 : ∃ a, findAccount
            (updateAccount st.accounts (debit sVal signer amount))
            (credit dVal amount).id = some a := ⟨dVal, hfind2⟩
        have eq2 := sumMint_updateAccount
          (updateAccount st.accounts (debit sVal signer amount))
          (credit dVal amount) m hex2
        have hco2 : contribOf
            (updateAccount st.accounts (debit sVal signer amount))
            (credit dVal amount).id m = contrib dVal m := by
          unfold contribOf
          rw [hfind2]
        rw [hco2] at eq2
        by_cases hm : sVal.mint = m
        · have hdm : dVal.mint = m := hmint.symm.trans hm
          have hs : contrib sVal m = sVal.amount := by
            simp [contrib, hm]
          have hd : contrib (debit sVal signer amount) m
              = sVal.amount - amount := by
            simp [contrib, debit, hm]
          have hv : contrib dVal m = dVal.amount := by
            simp [contrib, hdm]
          have hc : contrib (credit dVal amount) m
              = dVal.amount + amount := by
            simp [contrib, credit, hdm]
          omega
        · have hdm : dVal.mint ≠ m :=
            fun hh => hm (hmint.trans hh)
          have hs : contrib sVal m = 0 := by simp [contrib, hm]
          have hd : contrib (debit sVal signer amount) m = 0 := by
            simp [contrib, debit, hm]
          have hv : contrib dVal m = 0 := by simp [contrib, hdm]
          have hc : contrib (credit dVal amount) m = 0 := by
            simp [contrib, credit, hdm]
          omega
    · simp at h
  · simp at h

/-- **Theorem (d1).** A signer who is neither the owner nor the
    delegate can never transfer. -/
theorem transfer_unauthorized {st : State}
    {srcId dstId signer amount : Nat} {src dst : Account}
    (hsrc : findAccount st.accounts srcId = some src)
    (hdst : findAccount st.accounts dstId = some dst)
    (hown : signer ≠ src.owner)
    (hdel : ∀ d allowance, src.delegate = some (d, allowance) →
      signer ≠ d) :
    transfer st srcId dstId signer amount = none := by
  have hauth : authorized src signer amount = false := by
    unfold authorized
    rw [Bool.or_eq_false_iff]
    constructor
    · simp [hown]
    · cases hd : src.delegate with
      | none => rfl
      | some p =>
          obtain ⟨d, allowance⟩ := p
          simp [hdel d allowance hd]
  simp [transfer, hsrc, hdst, hauth]

/-- **Theorem (d2).** A delegate can never overspend its
    allowance. -/
theorem transfer_delegate_overspend {st : State}
    {srcId dstId signer amount : Nat} {src dst : Account}
    {d allowance : Nat}
    (hsrc : findAccount st.accounts srcId = some src)
    (hdst : findAccount st.accounts dstId = some dst)
    (hdel : src.delegate = some (d, allowance))
    (hsig : signer = d) (hown : signer ≠ src.owner)
    (hgt : allowance < amount) :
    transfer st srcId dstId signer amount = none := by
  have hown' : d ≠ src.owner := hsig ▸ hown
  have hauth : authorized src signer amount = false := by
    simp [authorized, hown', hdel, hsig, Nat.not_le.mpr hgt]
  simp [transfer, hsrc, hdst, hauth]

/-- **Theorem (d3).** A successful delegate transfer decreases
    the allowance by exactly the amount spent. -/
theorem transfer_delegate_allowance {st st' : State}
    {srcId dstId signer amount : Nat} {src dst : Account}
    {d allowance : Nat}
    (h : transfer st srcId dstId signer amount = some st')
    (hsrc : findAccount st.accounts srcId = some src)
    (hdst : findAccount st.accounts dstId = some dst)
    (hdel : src.delegate = some (d, allowance))
    (hsig : signer = d) (hown : signer ≠ src.owner)
    (hlt : amount < allowance) (hne : srcId ≠ dstId) :
    ∃ a', findAccount st'.accounts srcId = some a' ∧
      a'.delegate = some (d, allowance - amount) ∧
      a'.amount = src.amount - amount := by
  unfold transfer at h
  split at h
  · next sVal dVal hsrcE hdstE =>
    have h1 : src = sVal := by
      rw [hsrc] at hsrcE; exact Option.some.inj hsrcE
    have h2' : dst = dVal := by
      rw [hdst] at hdstE; exact Option.some.inj hdstE
    subst h1; subst h2'
    split at h
    · have h2 := Option.some.inj h
      subst h2
      have hne' : ¬(dstId = srcId) := fun hh => hne hh.symm
      rw [if_neg hne']
      have hspend : afterSpend src signer amount
          = some (d, allowance - amount) := by
        simp [afterSpend, hown, hdel, Nat.not_le.mpr hlt]
      have hf1 : findAccount
          (updateAccount st.accounts (debit src signer amount)) srcId
          = some (debit src signer amount) :=
        findAccount_updateAccount_of hsrc rfl
      refine ⟨debit src signer amount, ?_, hspend, rfl⟩
      rw [findAccount_updateAccount_ne
        (show srcId ≠ (credit dst amount).id by
          show srcId ≠ dst.id
          rw [findAccount_id hdst]; exact hne)]
      exact hf1
    · simp at h
  · simp at h

/-- **Theorem (d4).** A delegate transfer of exactly the
    allowance clears the delegate (SPL's rule). -/
theorem transfer_delegate_cleared {st st' : State}
    {srcId dstId signer amount : Nat} {src dst : Account}
    {d : Nat}
    (h : transfer st srcId dstId signer amount = some st')
    (hsrc : findAccount st.accounts srcId = some src)
    (hdst : findAccount st.accounts dstId = some dst)
    (hdel : src.delegate = some (d, amount))
    (hsig : signer = d) (hown : signer ≠ src.owner)
    (hne : srcId ≠ dstId) :
    ∃ a', findAccount st'.accounts srcId = some a' ∧
      a'.delegate = none ∧ a'.amount = src.amount - amount := by
  unfold transfer at h
  split at h
  · next sVal dVal hsrcE hdstE =>
    have h1 : src = sVal := by
      rw [hsrc] at hsrcE; exact Option.some.inj hsrcE
    have h2' : dst = dVal := by
      rw [hdst] at hdstE; exact Option.some.inj hdstE
    subst h1; subst h2'
    split at h
    · have h2 := Option.some.inj h
      subst h2
      have hne' : ¬(dstId = srcId) := fun hh => hne hh.symm
      rw [if_neg hne']
      have hspend : afterSpend src signer amount = none := by
        simp [afterSpend, hown, hdel]
      have hf1 : findAccount
          (updateAccount st.accounts (debit src signer amount)) srcId
          = some (debit src signer amount) :=
        findAccount_updateAccount_of hsrc rfl
      refine ⟨debit src signer amount, ?_, hspend, rfl⟩
      rw [findAccount_updateAccount_ne
        (show srcId ≠ (credit dst amount).id by
          show srcId ≠ dst.id
          rw [findAccount_id hdst]; exact hne)]
      exact hf1
    · simp at h
  · simp at h

/-- **Theorem.** A successful transfer between two distinct
    accounts lands the exact amounts: source debited, destination
    credited. -/
theorem transfer_amounts {st st' : State}
    {srcId dstId signer amount : Nat} {src dst : Account}
    (h : transfer st srcId dstId signer amount = some st')
    (hsrc : findAccount st.accounts srcId = some src)
    (hdst : findAccount st.accounts dstId = some dst)
    (hne : srcId ≠ dstId) :
    (∃ a', findAccount st'.accounts srcId = some a' ∧
      a'.amount = src.amount - amount) ∧
    (∃ a', findAccount st'.accounts dstId = some a' ∧
      a'.amount = dst.amount + amount) := by
  unfold transfer at h
  split at h
  · next sVal dVal hsrcE hdstE =>
    have h1 : src = sVal := by
      rw [hsrc] at hsrcE; exact Option.some.inj hsrcE
    have h2' : dst = dVal := by
      rw [hdst] at hdstE; exact Option.some.inj hdstE
    subst h1; subst h2'
    split at h
    · have h2 := Option.some.inj h
      subst h2
      have hne' : ¬(dstId = srcId) := fun hh => hne hh.symm
      rw [if_neg hne']
      constructor
      · refine ⟨debit src signer amount, ?_, rfl⟩
        have hf1 : findAccount
            (updateAccount st.accounts (debit src signer amount))
            srcId = some (debit src signer amount) :=
          findAccount_updateAccount_of hsrc rfl
        rw [findAccount_updateAccount_ne
          (show srcId ≠ (credit dst amount).id by
            show srcId ≠ dst.id
            rw [findAccount_id hdst]; exact hne)]
        exact hf1
      · refine ⟨credit dst amount, ?_, rfl⟩
        have hf2 : findAccount
            (updateAccount st.accounts (debit src signer amount))
            dstId = some dst := by
          rw [findAccount_updateAccount_ne
            (show dstId ≠ (debit src signer amount).id by
              show dstId ≠ src.id
              rw [findAccount_id hsrc]
              exact fun hh => hne hh.symm)]
          exact hdst
        exact findAccount_updateAccount_of hf2 rfl
    · simp at h
  · simp at h

/-- **Theorem (e1).** A frozen source can never transfer. -/
theorem transfer_frozen_src {st : State}
    {srcId dstId signer amount : Nat} {src dst : Account}
    (hsrc : findAccount st.accounts srcId = some src)
    (hdst : findAccount st.accounts dstId = some dst)
    (hf : src.frozen = true) :
    transfer st srcId dstId signer amount = none := by
  simp [transfer, hsrc, hdst, hf]

/-- **Theorem (e2).** A transfer to a frozen destination always
    fails. -/
theorem transfer_frozen_dst {st : State}
    {srcId dstId signer amount : Nat} {src dst : Account}
    (hsrc : findAccount st.accounts srcId = some src)
    (hdst : findAccount st.accounts dstId = some dst)
    (hf : dst.frozen = true) :
    transfer st srcId dstId signer amount = none := by
  simp [transfer, hsrc, hdst, hf]
/-! ## TransferChecked -/

/-- Checked transfer (SPL `TransferChecked`): as `transfer`,
    plus the instruction's `decimals` must equal the source
    mint's decimals. -/
def transferChecked (st : State) (srcId dstId signer amount
    decimals : Nat) : Option State :=
  match findAccount st.accounts srcId with
  | some src =>
      match findMint st.mints src.mint with
      | some m =>
          if m.decimals = decimals then
            transfer st srcId dstId signer amount
          else none
      | none => none
  | none => none

/-- **Theorem (f).** A checked transfer with the wrong decimals
    always fails. -/
theorem transferChecked_decimals {st : State}
    {srcId dstId signer amount decimals : Nat} {src : Account}
    {m : Mint}
    (hsrc : findAccount st.accounts srcId = some src)
    (hm : findMint st.mints src.mint = some m)
    (hne : m.decimals ≠ decimals) :
    transferChecked st srcId dstId signer amount decimals
      = none := by
  simp [transferChecked, hsrc, hm, hne]

/-! ## MintTo -/

/-- Mint `amount` of mint `mintId` into account `dstId`, signed
    by `signer` (SPL `MintTo`). Requires: the mint initialized,
    `signer` is its (still-extant) mint authority, the destination
    initialized, of that mint, and unfrozen. -/
def mintTo (st : State) (mintId dstId signer amount : Nat) :
    Option State :=
  match findMint st.mints mintId,
      findAccount st.accounts dstId with
  | some m, some dst =>
      if m.initialized && dst.initialized &&
          decide (dst.mint = mintId) && !dst.frozen &&
          decide (m.mintAuthority = some signer) then
        let dst' := credit dst amount
        let m' := { m with supply := m.supply + amount }
        some { st with
          accounts := updateAccount st.accounts dst',
          mints := updateMint st.mints m' }
      else none
  | _, _ => none

/-- **Theorem (b-mintTo).** A successful `mintTo` increases the
    mint's supply by exactly the amount — and it is the only
    balance instruction that changes supply at all (compare the
    `*_mints` preservation lemmas for transfer / approve / revoke
    / freeze / thaw / close). -/
theorem mintTo_supply {st st' : State}
    {mintId dstId signer amount : Nat} {dst : Account}
    {mm : Mint}
    (h : mintTo st mintId dstId signer amount = some st')
    (hm : findMint st.mints mintId = some mm)
    (hdst : findAccount st.accounts dstId = some dst) :
    ∃ m', findMint st'.mints mintId = some m' ∧
      m'.supply = mm.supply + amount := by
  unfold mintTo at h
  split at h
  · next mVal dVal hmE hdE =>
    have h1 : mm = mVal := by
      rw [hm] at hmE; exact Option.some.inj hmE
    have h2' : dst = dVal := by
      rw [hdst] at hdE; exact Option.some.inj hdE
    subst h1; subst h2'
    split at h
    · have h2 := Option.some.inj h
      subst h2
      exact ⟨{ mm with supply := mm.supply + amount },
        findMint_updateMint_of hm rfl, rfl⟩
    · simp at h
  · simp at h

/-- **Theorem (i, base).** If the mint authority is gone
    (renounced / never set), `mintTo` always fails — for every
    signer, destination, and amount. -/
theorem mintTo_no_authority {st : State}
    {mintId dstId signer amount : Nat} {mm : Mint}
    (hm : findMint st.mints mintId = some mm)
    (hauth : mm.mintAuthority = none) :
    mintTo st mintId dstId signer amount = none := by
  unfold mintTo
  rw [hm]
  cases hdst : findAccount st.accounts dstId with
  | none => rfl
  | some dst => simp [hauth]

/-- **Theorem.** A `mintTo` signed by anyone but the mint
    authority always fails. -/
theorem mintTo_unauthorized {st : State}
    {mintId dstId signer amount : Nat} {mm : Mint}
    (hm : findMint st.mints mintId = some mm)
    (h : mm.mintAuthority ≠ some signer) :
    mintTo st mintId dstId signer amount = none := by
  unfold mintTo
  rw [hm]
  cases hdst : findAccount st.accounts dstId with
  | none => rfl
  | some dst => simp [h]
/-- **Theorem (e3).** `mintTo` into a frozen account always
    fails. -/
theorem mintTo_frozen {st : State}
    {mintId dstId signer amount : Nat} {mm : Mint} {dst : Account}
    (hm : findMint st.mints mintId = some mm)
    (hdst : findAccount st.accounts dstId = some dst)
    (hf : dst.frozen = true) :
    mintTo st mintId dstId signer amount = none := by
  simp [mintTo, hm, hdst, hf]

/-- Checked mint (SPL `MintToChecked`): as `mintTo`, plus the
    instruction's `decimals` must equal the mint's decimals. -/
def mintToChecked (st : State) (mintId dstId signer amount
    decimals : Nat) : Option State :=
  match findMint st.mints mintId with
  | some m =>
      if m.decimals = decimals then
        mintTo st mintId dstId signer amount
      else none
  | none => none

/-- **Theorem (f′).** A checked mint with the wrong decimals
    always fails. -/
theorem mintToChecked_decimals {st : State}
    {mintId dstId signer amount decimals : Nat} {mm : Mint}
    (hm : findMint st.mints mintId = some mm)
    (hne : mm.decimals ≠ decimals) :
    mintToChecked st mintId dstId signer amount decimals
      = none := by
  simp [mintToChecked, hm, hne]

/-! ## Burn -/

/-- Burn `amount` from account `acctId`, signed by `signer`
    (SPL `Burn`): owner-or-delegate authorization, unfrozen,
    sufficient balance. Amount and supply drop together. -/
def burn (st : State) (acctId signer amount : Nat) : Option State :=
  match findAccount st.accounts acctId with
  | some a =>
      match findMint st.mints a.mint with
      | some m =>
          if !a.frozen && decide (amount ≤ a.amount) &&
              authorized a signer amount then
            let a' := debit a signer amount
            let m' := { m with supply := m.supply - amount }
            some { st with
              accounts := updateAccount st.accounts a',
              mints := updateMint st.mints m' }
          else none
      | none => none
  | none => none

/-- **Theorem (c).** A successful burn decreases the mint's
    supply by exactly the amount (and, when `amount ≤ supply`,
    supply-after + amount = supply-before). -/
theorem burn_supply {st st' : State} {acctId signer amount : Nat}
    {a : Account} {mm : Mint}
    (h : burn st acctId signer amount = some st')
    (ha : findAccount st.accounts acctId = some a)
    (hm : findMint st.mints a.mint = some mm) :
    ∃ m', findMint st'.mints a.mint = some m' ∧
      m'.supply = mm.supply - amount ∧
      (amount ≤ mm.supply → m'.supply + amount = mm.supply) := by
  unfold burn at h
  split at h
  · next aVal haE =>
    have h1 : a = aVal := by
      rw [ha] at haE; exact Option.some.inj haE
    subst h1
    split at h
    · next mVal hmE =>
      have h2' : mm = mVal := by
        rw [hm] at hmE; exact Option.some.inj hmE
      subst h2'
      split at h
      · have h2 := Option.some.inj h
        subst h2
        refine ⟨{ mm with supply := mm.supply - amount },
          findMint_updateMint_of hm rfl, rfl, ?_⟩
        intro hle
        simp [Nat.sub_add_cancel hle]
      · simp at h
    · simp at h
  · simp at h
/-- **Theorem (e4).** Burning from a frozen account always
    fails. -/
theorem burn_frozen {st : State} {acctId signer amount : Nat}
    {a : Account}
    (ha : findAccount st.accounts acctId = some a)
    (hf : a.frozen = true) :
    burn st acctId signer amount = none := by
  simp only [burn, ha, hf, Bool.false_and]
  cases findMint st.mints a.mint with
  | none => rfl
  | some m => rfl

/-! ## Approve / revoke -/

/-- Approve `delegate` to spend up to `amount` from account
    `acctId` (SPL `Approve`): owner-signed, account unfrozen. -/
def approve (st : State) (acctId signer delegate amount : Nat) :
    Option State :=
  match findAccount st.accounts acctId with
  | some a =>
      if decide (signer = a.owner) && !a.frozen then
        let a' := { a with delegate := some (delegate, amount) }
        some { st with accounts := updateAccount st.accounts a' }
      else none
  | none => none

/-- Revoke the delegate of account `acctId` (SPL `Revoke`):
    owner-signed. -/
def revoke (st : State) (acctId signer : Nat) : Option State :=
  match findAccount st.accounts acctId with
  | some a =>
      if decide (signer = a.owner) then
        let a' := { a with delegate := none }
        some { st with accounts := updateAccount st.accounts a' }
      else none
  | none => none

/-- **Theorem.** `approve` never touches the mint table (supply
    preservation, for (b)). -/
theorem approve_mints {st st' : State}
    {acctId signer delegate amount : Nat}
    (h : approve st acctId signer delegate amount = some st') :
    st'.mints = st.mints := by
  unfold approve at h
  split at h
  · next aVal _ =>
    split at h
    · have h2 := Option.some.inj h
      subst h2
      rfl
    · simp at h
  · simp at h

/-- **Theorem.** `revoke` never touches the mint table (supply
    preservation, for (b)). -/
theorem revoke_mints {st st' : State} {acctId signer : Nat}
    (h : revoke st acctId signer = some st') :
    st'.mints = st.mints := by
  unfold revoke at h
  split at h
  · next aVal _ =>
    split at h
    · have h2 := Option.some.inj h
      subst h2
      rfl
    · simp at h
  · simp at h

/-- **Theorem.** A successful `approve` sets exactly the given
    delegate and allowance. -/
theorem approve_delegate {st st' : State}
    {acctId signer delegate amount : Nat} {a : Account}
    (h : approve st acctId signer delegate amount = some st')
    (ha : findAccount st.accounts acctId = some a) :
    ∃ a', findAccount st'.accounts acctId = some a' ∧
      a'.delegate = some (delegate, amount) := by
  unfold approve at h
  split at h
  · next aVal haE =>
    have h1 : a = aVal := by
      rw [ha] at haE; exact Option.some.inj haE
    subst h1
    split at h
    · have h2 := Option.some.inj h
      subst h2
      exact ⟨{ a with delegate := some (delegate, amount) },
        findAccount_updateAccount_of ha rfl, rfl⟩
    · simp at h
  · simp at h

/-- **Theorem.** A successful `revoke` clears the delegate. -/
theorem revoke_delegate {st st' : State} {acctId signer : Nat}
    {a : Account}
    (h : revoke st acctId signer = some st')
    (ha : findAccount st.accounts acctId = some a) :
    ∃ a', findAccount st'.accounts acctId = some a' ∧
      a'.delegate = none := by
  unfold revoke at h
  split at h
  · next aVal haE =>
    have h1 : a = aVal := by
      rw [ha] at haE; exact Option.some.inj haE
    subst h1
    split at h
    · have h2 := Option.some.inj h
      subst h2
      exact ⟨{ a with delegate := none },
        findAccount_updateAccount_of ha rfl, rfl⟩
    · simp at h
  · simp at h

/-! ## SetAuthority -/

/-- Which mint authority `setAuthority` targets (SPL
    `AuthorityType::{MintTokens, FreezeAccount}`). -/
inductive MintAuthKind where
  | mintTokens
  | freezeAccount
deriving DecidableEq, Repr

/-- Which account authority `setAuthority` targets (SPL
    `AuthorityType::{AccountOwner, CloseAccount}`). -/
inductive AcctAuthKind where
  | accountOwner
  | closeAccount
deriving DecidableEq, Repr

/-- The current authority of the given kind on a mint. -/
def mintAuthOf (m : Mint) : MintAuthKind → Option Key
  | .mintTokens => m.mintAuthority
  | .freezeAccount => m.freezeAuthority

/-- The mint with the given kind's authority replaced. Only the
    authority field changes; supply and everything else are
    untouched. -/
def applyMintAuth (m : Mint) : MintAuthKind → Option Key → Mint
  | .mintTokens, na => { m with mintAuthority := na }
  | .freezeAccount, na => { m with freezeAuthority := na }

/-- Set a mint authority (SPL `SetAuthority` on a mint): the
    signer must be the *current* authority of that kind. Setting
    it to `none` renounces it — irreversibly, since no signer can
    then satisfy the check. -/
def setMintAuthority (st : State) (mintId : Nat)
    (kind : MintAuthKind) (signer : Key) (newAuth : Option Key) :
    Option State :=
  match findMint st.mints mintId with
  | some m =>
      if decide (mintAuthOf m kind = some signer) then
        let m' := applyMintAuth m kind newAuth
        some { st with mints := updateMint st.mints m' }
      else none
  | none => none
/-- Set an account authority (SPL `SetAuthority` on an account):
    `accountOwner` is owner-signed and the new owner is a key
    (cannot be renounced to none); `closeAccount` is owner- or
    close-authority-signed and sets/clears the close authority. -/
def setAccountAuthority (st : State) (acctId : Nat)
    (kind : AcctAuthKind) (signer : Key) (newAuth : Option Key) :
    Option State :=
  match findAccount st.accounts acctId with
  | some a =>
      match kind with
      | .accountOwner =>
          match newAuth with
          | some newOwner =>
              if decide (signer = a.owner) then
                let a' := { a with owner := newOwner }
                some { st with accounts := updateAccount st.accounts a' }
              else none
          | none => none
      | .closeAccount =>
          if decide (signer = a.owner) ||
              decide (a.closeAuthority = some signer) then
            let a' := { a with closeAuthority := newAuth }
            some { st with accounts := updateAccount st.accounts a' }
          else none
  | none => none

/-- **Theorem.** `setMintAuthority` changes the authority field
    only — the mint's supply is preserved. -/
theorem setMintAuthority_supply {st st' : State} {mintId : Nat}
    {kind : MintAuthKind} {signer : Key} {newAuth : Option Key}
    {mm : Mint}
    (h : setMintAuthority st mintId kind signer newAuth = some st')
    (hm : findMint st.mints mintId = some mm) :
    ∃ m', findMint st'.mints mintId = some m' ∧
      m'.supply = mm.supply := by
  unfold setMintAuthority at h
  split at h
  · next mVal hmE =>
    have h1 : mm = mVal := by
      rw [hm] at hmE; exact Option.some.inj hmE
    subst h1
    split at h
    · have h2 := Option.some.inj h
      subst h2
      refine ⟨applyMintAuth mm kind newAuth,
        findMint_updateMint_of hm (by
          cases kind with
          | mintTokens => rfl
          | freezeAccount => rfl), ?_⟩
      cases kind with
      | mintTokens => rfl
      | freezeAccount => rfl
    · simp at h
  · simp at h

/-- **Theorem (i).** Renunciation is forever: once
    `setMintAuthority … mintTokens … none` succeeds, `mintTo`
    fails on the resulting state for every signer, destination,
    and amount. (The base fact is `mintTo_no_authority`: with the
    authority `none`, no signer can satisfy `mintTo`'s check.) -/
theorem renounce_mintTo {st st' : State} {mintId signer : Key}
    {mm : Mint}
    (hm : findMint st.mints mintId = some mm)
    (h : setMintAuthority st mintId .mintTokens signer none
      = some st') :
    ∀ dstId s amount, mintTo st' mintId dstId s amount = none := by
  unfold setMintAuthority at h
  split at h
  · next mVal hmE =>
    have h1 : mm = mVal := by
      rw [hm] at hmE; exact Option.some.inj hmE
    subst h1
    split at h
    · have h2 := Option.some.inj h
      subst h2
      intro dstId s amount
      have hm' : findMint
          (updateMint st.mints
            (applyMintAuth mm .mintTokens none)) mintId
          = some (applyMintAuth mm .mintTokens none) :=
        findMint_updateMint_of hm rfl
      exact mintTo_no_authority hm' rfl
    · simp at h
  · simp at h
/-! ## Freeze / thaw -/

/-- Freeze account `acctId` (SPL `FreezeAccount`): the signer
    must be mint `mintId`'s freeze authority and the account must
    belong to that mint. -/
def freezeAccount (st : State) (mintId acctId signer : Nat) :
    Option State :=
  match findMint st.mints mintId,
      findAccount st.accounts acctId with
  | some m, some a =>
      if decide (a.mint = mintId) &&
          decide (m.freezeAuthority = some signer) then
        let a' := { a with frozen := true }
        some { st with accounts := updateAccount st.accounts a' }
      else none
  | _, _ => none

/-- Thaw account `acctId` (SPL `ThawAccount`): same authority
    rule as freeze. -/
def thawAccount (st : State) (mintId acctId signer : Nat) :
    Option State :=
  match findMint st.mints mintId,
      findAccount st.accounts acctId with
  | some m, some a =>
      if decide (a.mint = mintId) &&
          decide (m.freezeAuthority = some signer) then
        let a' := { a with frozen := false }
        some { st with accounts := updateAccount st.accounts a' }
      else none
  | _, _ => none

/-- **Theorem.** `freezeAccount` never touches the mint table
    (supply preservation, for (b)). -/
theorem freeze_mints {st st' : State} {mintId acctId signer : Nat}
    (h : freezeAccount st mintId acctId signer = some st') :
    st'.mints = st.mints := by
  unfold freezeAccount at h
  split at h
  · next mVal aVal _ _ =>
    split at h
    · have h2 := Option.some.inj h
      subst h2
      rfl
    · simp at h
  · simp at h

/-- **Theorem.** `thawAccount` never touches the mint table
    (supply preservation, for (b)). -/
theorem thaw_mints {st st' : State} {mintId acctId signer : Nat}
    (h : thawAccount st mintId acctId signer = some st') :
    st'.mints = st.mints := by
  unfold thawAccount at h
  split at h
  · next mVal aVal _ _ =>
    split at h
    · have h2 := Option.some.inj h
      subst h2
      rfl
    · simp at h
  · simp at h

/-- **Theorem (e5).** Freezing by anyone but the mint's freeze
    authority always fails (including when the freeze authority
    has been renounced to `none`). -/
theorem freeze_unauthorized {st : State}
    {mintId acctId signer : Nat} {mm : Mint} {a : Account}
    (hm : findMint st.mints mintId = some mm)
    (ha : findAccount st.accounts acctId = some a)
    (h : mm.freezeAuthority ≠ some signer) :
    freezeAccount st mintId acctId signer = none := by
  simp [freezeAccount, hm, ha, h]

/-- **Theorem.** A successful freeze marks the account frozen. -/
theorem freeze_facts {st st' : State} {mintId acctId signer : Nat}
    {a : Account}
    (h : freezeAccount st mintId acctId signer = some st')
    (ha : findAccount st.accounts acctId = some a) :
    ∃ a', findAccount st'.accounts acctId = some a' ∧
      a'.frozen = true := by
  unfold freezeAccount at h
  split at h
  · next mVal aVal _ haE =>
    have h1 : a = aVal := by
      rw [ha] at haE; exact Option.some.inj haE
    subst h1
    split at h
    · have h2 := Option.some.inj h
      subst h2
      exact ⟨{ a with frozen := true },
        findAccount_updateAccount_of ha rfl, rfl⟩
    · simp at h
  · simp at h

/-- **Theorem.** A successful thaw marks the account unfrozen. -/
theorem thaw_facts {st st' : State} {mintId acctId signer : Nat}
    {a : Account}
    (h : thawAccount st mintId acctId signer = some st')
    (ha : findAccount st.accounts acctId = some a) :
    ∃ a', findAccount st'.accounts acctId = some a' ∧
      a'.frozen = false := by
  unfold thawAccount at h
  split at h
  · next mVal aVal _ haE =>
    have h1 : a = aVal := by
      rw [ha] at haE; exact Option.some.inj haE
    subst h1
    split at h
    · have h2 := Option.some.inj h
      subst h2
      exact ⟨{ a with frozen := false },
        findAccount_updateAccount_of ha rfl, rfl⟩
    · simp at h
  · simp at h

/-! ## CloseAccount -/

/-- Close account `acctId` (SPL `CloseAccount`): the balance
    must be zero; the signer is the owner or the close authority.
    The account is removed and its lamports are paid to wallet
    `dest`. -/
def closeAccount (st : State) (acctId signer dest : Nat) :
    Option State :=
  match findAccount st.accounts acctId with
  | some a =>
      if decide (a.amount = 0) &&
          (decide (signer = a.owner) ||
            decide (a.closeAuthority = some signer)) then
        some { st with
          accounts := removeAccount st.accounts acctId,
          lamports := creditWallet st.lamports dest a.lamports }
      else none
  | none => none

/-- **Theorem.** `closeAccount` never touches the mint table
    (supply preservation, for (b)). -/
theorem close_mints {st st' : State} {acctId signer dest : Nat}
    (h : closeAccount st acctId signer dest = some st') :
    st'.mints = st.mints := by
  unfold closeAccount at h
  split at h
  · next aVal _ =>
    split at h
    · have h2 := Option.some.inj h
      subst h2
      rfl
    · simp at h
  · simp at h

/-- **Theorem (g1).** Closing an account with a nonzero balance
    always fails. -/
theorem close_nonzero {st : State} {acctId signer dest : Nat}
    {a : Account}
    (ha : findAccount st.accounts acctId = some a)
    (h : a.amount ≠ 0) :
    closeAccount st acctId signer dest = none := by
  simp [closeAccount, ha, h]

/-- **Theorem (g2).** Closing signed by anyone but the owner and
    the close authority always fails. -/
theorem close_unauthorized {st : State} {acctId signer dest : Nat}
    {a : Account}
    (ha : findAccount st.accounts acctId = some a)
    (hown : signer ≠ a.owner)
    (hclose : a.closeAuthority ≠ some signer) :
    closeAccount st acctId signer dest = none := by
  simp [closeAccount, ha, hown, hclose]

/-- **Theorem (g3).** A successful close pays the account's
    lamports to the destination wallet, exactly. -/
theorem close_facts {st st' : State} {acctId signer dest : Nat}
    {a : Account}
    (h : closeAccount st acctId signer dest = some st')
    (ha : findAccount st.accounts acctId = some a) :
    walletOf st'.lamports dest
      = walletOf st.lamports dest + a.lamports := by
  unfold closeAccount at h
  split at h
  · next aVal haE =>
    have h1 : a = aVal := by
      rw [ha] at haE; exact Option.some.inj haE
    subst h1
    split at h
    · have h2 := Option.some.inj h
      subst h2
      exact walletOf_creditWallet st.lamports dest a.lamports
    · simp at h
  · simp at h

/-! ## p-token addition 1: withdrawExcessLamports

    SIMD-0266. An account (or mint) whose lamport balance exceeds
    its rent-exempt reserve can withdraw the excess to a wallet.
    Two forms, exactly as specified: the token-account form is
    signed by the account owner and pays the owner's wallet; the
    mint form is signed by the mint authority and pays the
    authority's wallet. The reserve stays behind. -/

/-- Withdraw an account's excess lamports (owner-signed; the
    excess goes to the owner's wallet). -/
def withdrawExcessAccount (st : State) (acctId signer : Nat) :
    Option State :=
  match findAccount st.accounts acctId with
  | some a =>
      if decide (signer = a.owner) &&
          decide (a.rentExempt ≤ a.lamports) then
        let excess := a.lamports - a.rentExempt
        let a' := { a with lamports := a.rentExempt }
        some { st with
          accounts := updateAccount st.accounts a',
          lamports := creditWallet st.lamports a.owner excess }
      else none
  | none => none

/-- Withdraw a mint's excess lamports (mint-authority-signed;
    the excess goes to the authority's wallet). -/
def withdrawExcessMint (st : State) (mintId signer : Nat) :
    Option State :=
  match findMint st.mints mintId with
  | some m =>
      if decide (m.mintAuthority = some signer) &&
          decide (m.rentExempt ≤ m.lamports) then
        let excess := m.lamports - m.rentExempt
        let m' := { m with lamports := m.rentExempt }
        some { st with
          mints := updateMint st.mints m',
          lamports := creditWallet st.lamports signer excess }
      else none
  | none => none

/-- **Theorem.** A successful account-form withdrawal leaves the
    account holding exactly its rent-exempt reserve and credits
    the owner's wallet with exactly the excess. -/
theorem withdrawExcessAccount_facts {st st' : State}
    {acctId signer : Nat} {a : Account}
    (h : withdrawExcessAccount st acctId signer = some st')
    (ha : findAccount st.accounts acctId = some a)
    (hle : a.rentExempt ≤ a.lamports) :
    (∃ a', findAccount st'.accounts acctId = some a' ∧
      a'.lamports = a.rentExempt) ∧
    walletOf st'.lamports a.owner
      = walletOf st.lamports a.owner
        + (a.lamports - a.rentExempt) := by
  unfold withdrawExcessAccount at h
  split at h
  · next aVal haE =>
    have h1 : a = aVal := by
      rw [ha] at haE; exact Option.some.inj haE
    subst h1
    split at h
    · have h2 := Option.some.inj h
      subst h2
      constructor
      · exact ⟨{ a with lamports := a.rentExempt },
          findAccount_updateAccount_of ha rfl, rfl⟩
      · exact walletOf_creditWallet st.lamports a.owner
          (a.lamports - a.rentExempt)
    · simp at h
  · simp at h

/-! ## p-token addition 2: unwrapLamports

    SIMD-0266. Convert native (wrapped-SOL) tokens back to SOL:
    the token amount, the mint supply, and the account's lamports
    all drop by the unwrapped amount, and the owner's wallet
    gains the same amount. The account keeps its rent-exempt
    reserve. Native mints only. -/

/-- Unwrap `amount` of a native token back into lamports,
    owner-signed. -/
def unwrapLamports (st : State) (acctId signer amount : Nat) :
    Option State :=
  match findAccount st.accounts acctId with
  | some a =>
      match findMint st.mints a.mint with
      | some m =>
          if m.isNative && decide (signer = a.owner) &&
              decide (amount ≤ a.amount) &&
              decide (a.rentExempt + amount ≤ a.lamports) then
            let a' := { a with amount := a.amount - amount, lamports := a.lamports - amount }
            let m' := { m with supply := m.supply - amount }
            some { st with
              accounts := updateAccount st.accounts a',
              mints := updateMint st.mints m',
              lamports := creditWallet st.lamports a.owner amount }
          else none
      | none => none
  | none => none

/-- **Theorem.** A successful unwrap moves exactly `amount`
    from the token world to the lamport world: amount, supply,
    and account lamports each drop by `amount`, and the owner's
    wallet gains exactly `amount`. -/
theorem unwrapLamports_facts {st st' : State}
    {acctId signer amount : Nat} {a : Account} {mm : Mint}
    (h : unwrapLamports st acctId signer amount = some st')
    (ha : findAccount st.accounts acctId = some a)
    (hm : findMint st.mints a.mint = some mm) :
    (∃ a', findAccount st'.accounts acctId = some a' ∧
      a'.amount = a.amount - amount ∧
      a'.lamports = a.lamports - amount) ∧
    (∃ m', findMint st'.mints a.mint = some m' ∧
      m'.supply = mm.supply - amount) ∧
    walletOf st'.lamports a.owner
      = walletOf st.lamports a.owner + amount := by
  unfold unwrapLamports at h
  split at h
  · next aVal haE =>
    have h1 : a = aVal := by
      rw [ha] at haE; exact Option.some.inj haE
    subst h1
    split at h
    · next mVal hmE =>
      have h2' : mm = mVal := by
        rw [hm] at hmE; exact Option.some.inj hmE
      subst h2'
      split at h
      · have h2 := Option.some.inj h
        subst h2
        refine ⟨⟨{ a with amount := a.amount - amount, lamports := a.lamports - amount },
          findAccount_updateAccount_of ha rfl, rfl, rfl⟩,
          ⟨{ mm with supply := mm.supply - amount },
            findMint_updateMint_of hm rfl, rfl⟩, ?_⟩
        exact walletOf_creditWallet st.lamports a.owner amount
      · simp at h
    · simp at h
  · simp at h

/-- **Theorem.** Unwrapping a non-native mint's token always
    fails. -/
theorem unwrapLamports_not_native {st : State}
    {acctId signer amount : Nat} {a : Account} {mm : Mint}
    (ha : findAccount st.accounts acctId = some a)
    (hm : findMint st.mints a.mint = some mm)
    (hn : mm.isNative = false) :
    unwrapLamports st acctId signer amount = none := by
  simp [unwrapLamports, ha, hm, hn]

/-! ## p-token addition 3: batch

    SIMD-0266. One instruction carrying a list of token
    sub-instructions, executed in order, all-or-nothing. There is
    deliberately no `batch` constructor inside `Instr`, so a batch
    cannot contain a batch — matching the program, which forbids
    nested batches. -/

/-- The token instruction set (batch sub-instructions). -/
inductive Instr where
  | transfer (src dst signer amount : Nat)
  | transferChecked (src dst signer amount decimals : Nat)
  | mintTo (mint dst signer amount : Nat)
  | mintToChecked (mint dst signer amount decimals : Nat)
  | burn (acct signer amount : Nat)
  | approve (acct signer delegate amount : Nat)
  | revoke (acct signer : Nat)
  | setMintAuthority (mint : Nat) (kind : MintAuthKind)
      (signer : Key) (newAuth : Option Key)
  | setAccountAuthority (acct : Nat) (kind : AcctAuthKind)
      (signer : Key) (newAuth : Option Key)
  | freezeAccount (mint acct signer : Nat)
  | thawAccount (mint acct signer : Nat)
  | closeAccount (acct signer dest : Nat)
  | withdrawExcessAccount (acct signer : Nat)
  | withdrawExcessMint (mint signer : Nat)
  | unwrapLamports (acct signer amount : Nat)
deriving DecidableEq, Repr

/-- Execute one instruction. -/
def exec (st : State) : Instr → Option State
  | .transfer s d g a => transfer st s d g a
  | .transferChecked s d g a dec => transferChecked st s d g a dec
  | .mintTo m d g a => mintTo st m d g a
  | .mintToChecked m d g a dec => mintToChecked st m d g a dec
  | .burn a g amt => burn st a g amt
  | .approve a g d amt => approve st a g d amt
  | .revoke a g => revoke st a g
  | .setMintAuthority m k g na => setMintAuthority st m k g na
  | .setAccountAuthority a k g na => setAccountAuthority st a k g na
  | .freezeAccount m a g => freezeAccount st m a g
  | .thawAccount m a g => thawAccount st m a g
  | .closeAccount a g d => closeAccount st a g d
  | .withdrawExcessAccount a g => withdrawExcessAccount st a g
  | .withdrawExcessMint m g => withdrawExcessMint st m g
  | .unwrapLamports a g amt => unwrapLamports st a g amt

/-- Execute a batch (p-token `Batch`, discriminator 255):
    sub-instructions in order; if any fails, the whole batch
    fails and the caller's state is untouched. -/
def batch (st : State) : List Instr → Option State
  | [] => some st
  | i :: rest =>
      match exec st i with
      | some st' => batch st' rest
      | none => none

/-- **Theorem (h1).** The empty batch is the identity. -/
theorem batch_nil (st : State) : batch st [] = some st := rfl

/-- **Theorem (h2).** A batch whose head succeeds is sequential
    composition: run the head, then the rest on the result. -/
theorem batch_cons_success {st st' : State} {i : Instr}
    {rest : List Instr}
    (h : exec st i = some st') :
    batch st (i :: rest) = batch st' rest := by
  simp [batch, h]

/-- **Theorem (h3).** If the first sub-instruction fails, the
    whole batch fails — and since `batch` returns `none`, the
    caller's state is unchanged: the batch is atomic. -/
theorem batch_fail_first {st : State} {i : Instr}
    {rest : List Instr} (h : exec st i = none) :
    batch st (i :: rest) = none := by
  simp [batch, h]

/-- **Theorem (h4).** Atomicity at any depth: if the tail batch
    fails from the intermediate state, the whole batch fails. -/
theorem batch_fail_rest {st st' : State} {i : Instr}
    {rest : List Instr}
    (h : exec st i = some st') (hfail : batch st' rest = none) :
    batch st (i :: rest) = none := by
  simp [batch, h, hfail]

/-! ## Demo -/

/-- Demo accessor: a mint's supply, if the mint exists. -/
def supplyOf (st : State) (mintId : Nat) : Option Nat :=
  (findMint st.mints mintId).map Mint.supply

/-- Demo accessor: an account's token balance, if it exists. -/
def amountOf (st : State) (acctId : Nat) : Option Nat :=
  (findAccount st.accounts acctId).map Account.amount

/-- Demo accessor: an account's delegate slot, if it exists. -/
def delegateOf (st : State) (acctId : Nat) :
    Option (Option (Key × Nat)) :=
  (findAccount st.accounts acctId).map Account.delegate

/-- Demo accessor: an account's frozen flag, if it exists. -/
def frozenOf (st : State) (acctId : Nat) : Option Bool :=
  (findAccount st.accounts acctId).map Account.frozen

/-- Demo accessor: an account's lamports, if it exists. -/
def acctLamportsOf (st : State) (acctId : Nat) : Option Nat :=
  (findAccount st.accounts acctId).map Account.lamports

/-- The demo scenario: two mints (a plain mint 1, decimals 6,
    and a native mint 2, decimals 9), four accounts, and a tour
    of the whole instruction set — delegation, freeze/thaw, burn,
    the three p-token additions, authority renunciation, and
    close — with the failure case of every rule exercised. Every
    check evaluates the model above; nothing is hard-coded. -/
def demoMain : IO Unit := do
  IO.println "p-token (SIMD-0266) — Lean model of the Pinocchio token program"
  IO.println "program id TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA (same as SPL Token)"
  -- Keys: mint authority 11, freeze authority 12, Alice 21,
  -- Bob 22, Carol 23, Dave (delegate) 24.
  let s0 := emptyState
  let s1 := (initializeMint s0 1 6 (some 11) (some 12) false
    5000 1000).getD s0
  let s2 := (initializeMint s1 2 9 (some 11) none true
    0 0).getD s1
  let s3 := (initializeAccount s2 101 1 21 10000 890).getD s2
  let s4 := (initializeAccount s3 102 1 22 5000 890).getD s3
  let s5 := (initializeAccount s4 103 1 23 2000 890).getD s4
  let s6 := (initializeAccount s5 201 2 21 7030 2030).getD s5
  IO.println "setup: mint 1 (dec 6) + native mint 2 (dec 9); accounts 101 Alice, 102 Bob, 103 Carol, 201 Alice/native"
  let s7 := (mintTo s6 1 101 11 1000).getD s6
  let s8 := (mintTo s7 2 201 11 5000).getD s7
  IO.println "minted 1000 of mint 1 to Alice; 5000 native to Alice"
  let s9 := (transfer s8 101 102 21 300).getD s8
  let f1 := transferChecked s9 101 102 21 100 5
  let s10 := (transferChecked s9 101 102 21 100 6).getD s9
  let s11 := (approve s10 101 21 24 200).getD s10
  let s12 := (transfer s11 101 102 24 150).getD s11
  let s13 := (transfer s12 101 102 24 50).getD s12
  IO.println "delegate Dave spent 150 then the last 50 of his 200 allowance"
  let f2 := transfer s13 101 102 24 1
  let f3 := transfer s13 101 102 23 1
  let f4 := transfer s13 101 102 21 10000
  let s14 := (approve s13 101 21 24 75).getD s13
  let f5 := revoke s14 101 22
  let s15 := (revoke s14 101 21).getD s14
  let f6 := freezeAccount s15 1 101 21
  let s16 := (freezeAccount s15 1 102 12).getD s15
  let f7 := transfer s16 101 102 21 10
  let f8 := transfer s16 102 101 22 10
  let f9 := mintTo s16 1 102 11 10
  let s17 := (thawAccount s16 1 102 12).getD s16
  IO.println "account 102 frozen by the freeze authority, then thawed"
  let s18 := (transfer s17 102 101 22 50).getD s17
  let s19 := (burn s18 102 22 100).getD s18
  let s20 := (freezeAccount s19 1 102 12).getD s19
  let f10 := burn s20 102 22 10
  let s21 := (thawAccount s20 1 102 12).getD s20
  let f11 := mintTo s21 1 101 21 10
  let f12 := mintToChecked s21 1 101 11 10 9
  let s22 := (batch s21 [.transfer 101 102 21 50,
    .transfer 102 101 22 20]).getD s21
  let f13 := batch s21 [.transfer 101 102 21 50,
    .transfer 101 102 21 99999, .transfer 102 101 22 20]
  IO.println "batch of two transfers landed; a batch with an overspend aborted whole"
  let s23 := (transfer s22 101 101 21 100).getD s22
  let s24 := (withdrawExcessAccount s23 101 21).getD s23
  let f14 := withdrawExcessAccount s24 102 21
  IO.println "account 101 withdrew its excess lamports down to the rent reserve"
  let s25 := (unwrapLamports s24 201 21 2000).getD s24
  let f15 := unwrapLamports s25 101 21 100
  IO.println "unwrapped 2000 native tokens back to lamports"
  let f16 := setMintAuthority s25 1 .mintTokens 21 none
  let s26 := (setMintAuthority s25 1 .mintTokens 11 none).getD s25
  let f17 := mintTo s26 1 101 11 10
  let s27 := (setMintAuthority s26 1 .freezeAccount 12 none).getD s26
  let f18 := freezeAccount s27 1 101 12
  IO.println "mint and freeze authorities renounced — mintTo and freeze are impossible now"
  let f19 := closeAccount s27 101 21 21
  let f20 := closeAccount s27 103 21 21
  let s28 := (closeAccount s27 103 23 23).getD s27
  IO.println "Carol closed her empty account 103 and took its lamports"
  let checks : List (String × Bool) := [
    ("setup: mint 1 initialized, supply 0",
      supplyOf s6 1 == some 0),
    ("mintTo: mint 1 supply is 1000",
      supplyOf s7 1 == some 1000),
    ("mintTo: Alice's account 101 holds 1000",
      amountOf s7 101 == some 1000),
    ("mintTo: native mint 2 supply is 5000",
      supplyOf s8 2 == some 5000),
    ("transfer: Alice 700 after sending 300",
      amountOf s9 101 == some 700),
    ("transfer: Bob 300 after receiving 300",
      amountOf s9 102 == some 300),
    ("transferChecked: decimals 5 rejected for mint 1",
      f1.isNone),
    ("transferChecked: decimals 6 lands — Alice 600",
      amountOf s10 101 == some 600),
    ("transferChecked: Bob 400",
      amountOf s10 102 == some 400),
    ("approve: delegate is Dave with allowance 200",
      delegateOf s11 101 == some (some (24, 200))),
    ("delegate spend: Alice 450 after Dave spends 150",
      amountOf s12 101 == some 450),
    ("delegate spend: allowance down to exactly 50",
      delegateOf s12 101 == some (some (24, 50))),
    ("delegate spend of the last 50: Alice 400",
      amountOf s13 101 == some 400),
    ("delegate cleared at zero (SPL rule)",
      delegateOf s13 101 == some none),
    ("cleared delegate cannot spend any more",
      f2.isNone),
    ("stranger Carol cannot transfer Alice's tokens",
      f3.isNone),
    ("transfer above the balance rejected",
      f4.isNone),
    ("approve again: delegate Dave with allowance 75",
      delegateOf s14 101 == some (some (24, 75))),
    ("revoke by non-owner Bob rejected",
      f5.isNone),
    ("revoke by owner clears the delegate",
      delegateOf s15 101 == some none),
    ("freeze by non-freeze-authority Alice rejected",
      f6.isNone),
    ("freeze by freeze authority: account 102 frozen",
      frozenOf s16 102 == some true),
    ("transfer to a frozen account rejected",
      f7.isNone),
    ("transfer from a frozen account rejected",
      f8.isNone),
    ("mintTo to a frozen account rejected",
      f9.isNone),
    ("thaw: account 102 unfrozen",
      frozenOf s17 102 == some false),
    ("post-thaw transfer: Bob 550",
      amountOf s18 102 == some 550),
    ("post-thaw transfer: Alice 450",
      amountOf s18 101 == some 450),
    ("burn: Bob 450 after burning 100",
      amountOf s19 102 == some 450),
    ("burn: mint 1 supply down to exactly 900",
      supplyOf s19 1 == some 900),
    ("burn from a frozen account rejected",
      f10.isNone),
    ("mintTo by non-authority Alice rejected",
      f11.isNone),
    ("mintToChecked: decimals 9 rejected for mint 1",
      f12.isNone),
    ("batch: both transfers land — Alice 420",
      amountOf s22 101 == some 420),
    ("batch: Bob 480 after the batch",
      amountOf s22 102 == some 480),
    ("batch: an overspending middle instruction aborts the whole batch",
      f13.isNone),
    ("batch: the empty batch is the identity",
      decide (batch s22 [] = some s22)),
    ("self-transfer nets to zero — Alice still 420",
      amountOf s23 101 == some 420),
    ("withdrawExcessLamports: account 101 keeps only its 890 rent reserve",
      acctLamportsOf s24 101 == some 890),
    ("withdrawExcessLamports: Alice's wallet gains the 9110 excess",
      walletOf s24.lamports 21 == 9110),
    ("withdrawExcessLamports by non-owner Alice on Bob's account rejected",
      f14.isNone),
    ("unwrapLamports: wrapped balance down to 3000",
      amountOf s25 201 == some 3000),
    ("unwrapLamports: account 201 lamports 5030 (reserve kept)",
      acctLamportsOf s25 201 == some 5030),
    ("unwrapLamports: native supply down to 3000",
      supplyOf s25 2 == some 3000),
    ("unwrapLamports: Alice's wallet gains 2000 (11110 total)",
      walletOf s25.lamports 21 == 11110),
    ("unwrapLamports on a non-native mint rejected",
      f15.isNone),
    ("setAuthority by non-authority Alice rejected",
      f16.isNone),
    ("renounced mint authority: mintTo impossible forever",
      f17.isNone),
    ("renounced freeze authority: freeze impossible",
      f18.isNone),
    ("closeAccount with a nonzero balance rejected",
      f19.isNone),
    ("closeAccount by non-owner Alice rejected",
      f20.isNone),
    ("closeAccount: Carol's account 103 is removed",
      amountOf s28 103 == none),
    ("closeAccount: Carol's wallet paid the account's 2000 lamports",
      walletOf s28.lamports 23 == 2000),
    ("final: mint 1 supply is 900 (1000 minted, 100 burned)",
      supplyOf s28 1 == some 900) ]
  let mut passed := 0
  for (name, ok) in checks do
    IO.println (if ok then s!"PASS {name}" else s!"FAIL {name}")
    if ok then passed := passed + 1
  IO.println s!"SUMMARY: {passed}/{checks.length} checks passed"
  if passed = checks.length then
    IO.println "RESULT: PASS"
  else
    IO.println "RESULT: FAIL"
    IO.Process.exit 1

end Poc.PToken
