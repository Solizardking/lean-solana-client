/-
# Post-quantum agent authority: Winternitz one-time signatures

Parameter set (stated here, next to the spec):

* Winternitz width w = 16. Each message digit is a nibble, chain length 15.
* A message is three nibbles: a tag, and two payload nibbles.
* The checksum is `Σ (15 − dᵢ)` over those three digits, encoded as two nibbles
  (high, low). Five hash chains in total.
* The hash is a 32-bit mixer iterated as a chain, not SHA-256 and not Keccak,
  and not RFC 8391's w = 16 / 67-chain SHA-256 construction. It is also not the
  Solana-vault w = 256 / 34-chain construction. The mixer is small enough for
  the Lean kernel to evaluate sign and verify.

Moving funds and performing an action both go through `verifyChains` on a fresh
public key. Success appends the key id to `used`. The same key then rejects a
replay and a second distinct message. An Ed25519-shaped 64-byte blob is not a
chain signature and is rejected. This module has no Ed25519 verifier.

## What the theorems do and do not say

Proved here: sign/verify correctness for every key and every valid message,
verify soundness (what an accepted signature satisfies chain by chain), the
checksum domination lemma that is the combinatorial heart of W-OTS (for two
distinct valid messages, some digit of the second is strictly below the first,
so a forger must walk a chain *backwards*), one-time use, and fund
conservation.

Not claimed: cryptographic unforgeability. The toy mixer `H` is a bijection on
32-bit words (`H_injective_on_words`, proved via the explicit inverse `Hinv`),
so it is not one-way and anyone can invert a chain. `forgery_needs_chain_preimage` states the honest
reduction: a forgery yields a preimage of a published chain value, which is
hard only if the hash is one-way, and this one is not. Swapping `H` for
SHA-256 changes the assumption, not the reduction.
-/

namespace Metaplex.Winternitz

def modulus : Nat := 4294967296

/-- One round of the 32-bit chain hash. -/
def H (x : Nat) : Nat :=
  let x := (x + 0x9E3779B9) % modulus
  let x := x ^^^ (x >>> 16)
  let x := (x * 0x85EBCA6B) % modulus
  x ^^^ (x >>> 13)

/-- `hashN n x` is H applied n times. `hashN 0` is the identity. -/
def hashN : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => H (hashN n x)

def chainEnd : Nat := 15

def publicChain (secret : Nat) : Nat :=
  hashN chainEnd secret

def checksum (digits : List Nat) : Nat :=
  digits.foldl (init := 0) fun acc d => acc + (chainEnd - d)

/-- Three message nibbles plus two checksum nibbles. -/
def allDigits (msg : List Nat) : List Nat :=
  let c := checksum msg
  msg ++ [c / 16, c % 16]

def signChains (secrets digits : List Nat) : List Nat :=
  List.zipWith (fun sk d => hashN d sk) secrets digits

def publicChains (secrets : List Nat) : List Nat :=
  secrets.map publicChain

def verifyChains (publics signatures digits : List Nat) : Bool :=
  match publics, signatures, digits with
  | [], [], [] => true
  | pk :: pks, sig :: sigs, d :: ds =>
      d < 16 && hashN (chainEnd - d) sig == pk && verifyChains pks sigs ds
  | _, _, _ => false

structure SecretKey where
  id : Nat
  chains : List Nat
  deriving DecidableEq, Repr

structure PublicKey where
  id : Nat
  chains : List Nat
  deriving DecidableEq, Repr

def toPublic (sk : SecretKey) : PublicKey :=
  { id := sk.id, chains := publicChains sk.chains }

def signKey (sk : SecretKey) (msg : List Nat) : List Nat :=
  signChains sk.chains (allDigits msg)

structure PqAgent where
  funds : Nat
  actions : List Nat
  used : List Nat
  deriving DecidableEq, Repr

inductive PqErr where
  | badSig
  | consumed
  | insufficient
  | badAmount
  deriving DecidableEq, Repr

def moveDigits (amount dest : Nat) : List Nat :=
  [0, amount, dest]

def actionDigits (actionId : Nat) : List Nat :=
  [1, actionId, 0]

def authorize (a : PqAgent) (pk : PublicKey) (digits : List Nat) (sig : List Nat)
    (next : PqAgent) : Except PqErr PqAgent :=
  if a.used.any fun id => id == pk.id then .error .consumed
  else if !verifyChains pk.chains sig digits then .error .badSig
  else .ok { next with used := pk.id :: a.used }

/-- Fund move. Succeeds only under a valid Winternitz signature, then consumes the key.
    `amount` and `dest` must fit in one nibble so the signed digits are the amounts. -/
def moveFunds (a : PqAgent) (pk : PublicKey) (sig : List Nat) (amount dest : Nat) :
    Except PqErr PqAgent :=
  if amount ≥ 16 || dest ≥ 16 then .error .badAmount
  else if amount > a.funds then .error .insufficient
  else
    authorize a pk (allDigits (moveDigits amount dest)) sig
      { a with funds := a.funds - amount }

/-- Agent action. Same one-time Winternitz gate as `moveFunds`. -/
def performAction (a : PqAgent) (pk : PublicKey) (sig : List Nat) (actionId : Nat) :
    Except PqErr PqAgent :=
  if actionId ≥ 16 then .error .badAmount
  else
    authorize a pk (allDigits (actionDigits actionId)) sig
      { a with actions := a.actions ++ [actionId] }

/-! Keys and messages used by the theorems. Secrets never enter `moveFunds`. -/

def keyFund : SecretKey := { id := 1, chains := [11, 22, 33, 44, 55] }
def keyAct : SecretKey := { id := 2, chains := [2, 4, 6, 8, 10] }
def keyOnce : SecretKey := { id := 3, chains := [7, 9, 13, 17, 19] }

def startAgent : PqAgent := { funds := 20, actions := [], used := [] }

def fundAmount : Nat := 4
def fundDest : Nat := 7
def actionId : Nat := 9
def onceAction : Nat := 3
def onceActionNext : Nat := 4

def fundSig : List Nat := signKey keyFund (moveDigits fundAmount fundDest)
def actSig : List Nat := signKey keyAct (actionDigits actionId)
def onceSig : List Nat := signKey keyOnce (actionDigits onceAction)
def onceSigNext : List Nat := signKey keyOnce (actionDigits onceActionNext)
def fundSigOther : List Nat := signKey keyFund (moveDigits 5 fundDest)

/-- 64-byte blob, the size of an Ed25519 signature. Not a Winternitz chain sig. -/
def ed25519SigShape : List Nat := List.replicate 64 1

def fundThenAction : Except PqErr PqAgent :=
  match moveFunds startAgent (toPublic keyFund) fundSig fundAmount fundDest with
  | .error e => .error e
  | .ok a => performAction a (toPublic keyAct) actSig actionId

def replayFund : Except PqErr PqAgent :=
  match moveFunds startAgent (toPublic keyFund) fundSig fundAmount fundDest with
  | .error e => .error e
  | .ok a => moveFunds a (toPublic keyFund) fundSig fundAmount fundDest

def secondFundMessage : Except PqErr PqAgent :=
  match moveFunds startAgent (toPublic keyFund) fundSig fundAmount fundDest with
  | .error e => .error e
  | .ok a => moveFunds a (toPublic keyFund) fundSigOther 5 fundDest

def onceThenAgain : Except PqErr PqAgent :=
  match performAction startAgent (toPublic keyOnce) onceSig onceAction with
  | .error e => .error e
  | .ok a => performAction a (toPublic keyOnce) onceSigNext onceActionNext

def freshOnce : Except PqErr PqAgent :=
  performAction startAgent (toPublic keyOnce) onceSig onceAction

def ed25519Rejected : Except PqErr PqAgent :=
  moveFunds startAgent (toPublic keyFund) ed25519SigShape fundAmount fundDest

def badSigRejected : Except PqErr PqAgent :=
  moveFunds startAgent (toPublic keyFund) [0, 0, 0, 0, 0] fundAmount fundDest
/-! ## Theorems -/

/-- A message is valid when it is three nibbles. -/
def ValidMsg (m : List Nat) : Prop := m.length = 3 ∧ ∀ d ∈ m, d < 16

theorem hashN_add (m n x : Nat) : hashN (m + n) x = hashN m (hashN n x) := by
  induction m with
  | zero => simp [hashN]
  | succ k ih => rw [Nat.succ_add]; simp [hashN, ih]

/-- Concrete form of the digits of a valid message. -/
theorem allDigits_three (a b c : Nat) :
    allDigits [a, b, c] =
      [a, b, c, ((15 - a) + (15 - b) + (15 - c)) / 16, ((15 - a) + (15 - b) + (15 - c)) % 16] := by
  simp [allDigits, checksum, chainEnd, List.foldl]

theorem allDigits_valid {m : List Nat} (hm : ValidMsg m) :
    (allDigits m).length = 5 ∧ ∀ d ∈ allDigits m, d < 16 := by
  obtain ⟨hl, hd⟩ := hm
  match m, hl with
  | [a, b, c], _ =>
    have ha := hd a (by simp); have hb := hd b (by simp); have hc := hd c (by simp)
    rw [allDigits_three]
    refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl | rfl | rfl) <;> omega

theorem verifyChains_signChains (secrets digits : List Nat)
    (hlen : secrets.length = digits.length) (hd : ∀ d ∈ digits, d < 16) :
    verifyChains (publicChains secrets) (signChains secrets digits) digits = true := by
  induction secrets generalizing digits with
  | nil => cases digits <;> simp_all [verifyChains, publicChains, signChains]
  | cons sk sks ih =>
    cases digits with
    | nil => simp at hlen
    | cons d ds =>
      have hd0 : d < 16 := hd d (by simp)
      have := ih ds (by simpa using hlen) (fun x hx => hd x (by simp [hx]))
      simp only [publicChains, signChains, List.map_cons, List.zipWith_cons_cons,
        verifyChains] at this ⊢
      have hc : hashN (chainEnd - d) (hashN d sk) = publicChain sk := by
        rw [← hashN_add]; unfold publicChain chainEnd; congr 1; omega
      simp [hd0, hc, this]

/-- **Correctness.** The honest signature on any valid message verifies under
    the matching public key, for every 5-chain secret key. -/
theorem verify_sign_correct (sk : SecretKey) (m : List Nat) (hk : sk.chains.length = 5)
    (hm : ValidMsg m) :
    verifyChains (toPublic sk).chains (signKey sk m) (allDigits m) = true := by
  obtain ⟨hl, hd⟩ := allDigits_valid hm
  exact verifyChains_signChains _ _ (by omega) hd

/-- **Soundness.** An accepted signature has one entry per digit, every digit
    is a nibble, and each entry hashes forward to its public chain value. -/
theorem verifyChains_sound :
    ∀ (pks sigs ds : List Nat), verifyChains pks sigs ds = true →
      pks.length = ds.length ∧ sigs.length = ds.length ∧
      ∀ i (h1 : i < ds.length) (h2 : i < sigs.length) (h3 : i < pks.length),
        ds[i] < 16 ∧ hashN (chainEnd - ds[i]) sigs[i] = pks[i]
  | [], [], [], _ => by simp
  | pk :: pks, sig :: sigs, d :: ds, h => by
    simp only [verifyChains, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hd, hh⟩, hr⟩ := h
    obtain ⟨l1, l2, ih⟩ := verifyChains_sound pks sigs ds hr
    refine ⟨by simp [l1], by simp [l2], ?_⟩
    intro i h1 h2 h3
    cases i with
    | zero => exact ⟨hd, hh⟩
    | succ j => simpa using ih j (by simpa using h1) (by simpa using h2) (by simpa using h3)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp_all [verifyChains]

/-- A signature of the wrong length (for example a 64-byte Ed25519 blob) never
    verifies against a 5-digit message. -/
theorem verify_rejects_wrong_length (pks sigs ds : List Nat) (h : sigs.length ≠ ds.length) :
    verifyChains pks sigs ds = false := by
  cases hv : verifyChains pks sigs ds
  · rfl
  · exact absurd (verifyChains_sound pks sigs ds hv).2.1 h

/-- **Checksum domination** (the W-OTS combinatorial lemma). For distinct
    valid messages `m ≠ m'`, some position of `allDigits m'` is strictly
    smaller than the same position of `allDigits m`. So the signature on `m`
    can only be extended to `m'` by inverting a hash chain at that position. -/
theorem checksum_domination {m m' : List Nat} (hm : ValidMsg m) (hm' : ValidMsg m')
    (hne : m ≠ m') :
    ∃ i, ∃ (_ : i < 5), ∃ (h1 : i < (allDigits m').length) (h2 : i < (allDigits m).length),
      (allDigits m')[i] < (allDigits m)[i] := by
  obtain ⟨hl, hd⟩ := hm
  obtain ⟨hl', hd'⟩ := hm'
  match m, hl, m', hl' with
  | [a, b, c], _, [a', b', c'], _ =>
    have ha := hd a (by simp); have hb := hd b (by simp); have hc := hd c (by simp)
    have ha' := hd' a' (by simp); have hb' := hd' b' (by simp); have hc' := hd' c' (by simp)
    simp only [allDigits_three]
    by_cases h0 : a' < a
    · exact ⟨0, by omega, by simp, by simp, by simpa using h0⟩
    by_cases h1 : b' < b
    · exact ⟨1, by omega, by simp, by simp, by simpa using h1⟩
    by_cases h2 : c' < c
    · exact ⟨2, by omega, by simp, by simp, by simpa using h2⟩
    have hneq : a ≠ a' ∨ b ≠ b' ∨ c ≠ c' := by
      by_cases e1 : a = a'
      · by_cases e2 : b = b'
        · by_cases e3 : c = c'
          · exact absurd (by rw [e1, e2, e3]) hne
          · exact Or.inr (Or.inr e3)
        · exact Or.inr (Or.inl e2)
      · exact Or.inl e1
    have hlt : (15 - a') + (15 - b') + (15 - c') < (15 - a) + (15 - b) + (15 - c) := by omega
    by_cases h3 : ((15 - a') + (15 - b') + (15 - c')) / 16 < ((15 - a) + (15 - b) + (15 - c)) / 16
    · exact ⟨3, by omega, by simp, by simp, by simpa using h3⟩
    · exact ⟨4, by omega, by simp, by simp, by simp; omega⟩

/-- A consumed key rejects every message. -/
theorem authorize_consumed (a : PqAgent) (pk : PublicKey) (digits sig : List Nat) (next : PqAgent)
    (h : pk.id ∈ a.used) : authorize a pk digits sig next = .error .consumed := by
  have : (a.used.any fun id => id == pk.id) = true := List.any_eq_true.mpr ⟨pk.id, h, by simp⟩
  simp [authorize, this]

theorem authorize_ok {a a' next : PqAgent} {pk : PublicKey} {digits sig : List Nat}
    (h : authorize a pk digits sig next = .ok a') :
    pk.id ∉ a.used ∧ verifyChains pk.chains sig digits = true ∧
    a' = { next with used := pk.id :: a.used } := by
  unfold authorize at h
  split at h; · simp at h
  rename_i h1
  split at h; · simp at h
  rename_i h2
  simp at h
  refine ⟨?_, by simpa using h2, h.symm⟩
  intro hm; exact h1 (List.any_eq_true.mpr ⟨pk.id, hm, by simp⟩)

/-- A successful fund move used a valid Winternitz signature over exactly
    `(amount, dest)`, debited exactly `amount`, consumed the key, and left
    actions alone. -/
theorem moveFunds_ok {a a' : PqAgent} {pk : PublicKey} {sig : List Nat} {amount dest : Nat}
    (h : moveFunds a pk sig amount dest = .ok a') :
    verifyChains pk.chains sig (allDigits (moveDigits amount dest)) = true ∧
    pk.id ∉ a.used ∧ a'.funds + amount = a.funds ∧ a'.actions = a.actions ∧
    a'.used = pk.id :: a.used := by
  unfold moveFunds at h
  split at h; · simp at h
  split at h; · simp at h
  rename_i _ hf
  obtain ⟨hu, hv, he⟩ := authorize_ok h
  subst he
  refine ⟨hv, hu, ?_, rfl, rfl⟩
  simp; omega

theorem performAction_ok {a a' : PqAgent} {pk : PublicKey} {sig : List Nat} {act : Nat}
    (h : performAction a pk sig act = .ok a') :
    verifyChains pk.chains sig (allDigits (actionDigits act)) = true ∧
    pk.id ∉ a.used ∧ a'.funds = a.funds ∧ a'.actions = a.actions ++ [act] ∧
    a'.used = pk.id :: a.used := by
  unfold performAction at h
  split at h; · simp at h
  obtain ⟨hu, hv, he⟩ := authorize_ok h
  subst he
  exact ⟨hv, hu, rfl, rfl, rfl⟩

/-- Once any operation succeeds under a key, the key is consumed. -/
theorem moveFunds_marks_used {a a' : PqAgent} {pk sig amount dest}
    (h : moveFunds a pk sig amount dest = .ok a') : pk.id ∈ a'.used := by
  simp [(moveFunds_ok h).2.2.2.2]

theorem performAction_marks_used {a a' : PqAgent} {pk sig act}
    (h : performAction a pk sig act = .ok a') : pk.id ∈ a'.used := by
  simp [(performAction_ok h).2.2.2.2]

/-- **One-time use.** After a key authorizes anything, no later fund move and
    no later action succeeds under a public key with the same id, for any
    signature and any message. -/
theorem consumed_key_never_reused (a : PqAgent) (pk pk' : PublicKey) (hid : pk'.id = pk.id)
    (h : pk.id ∈ a.used) :
    (∀ sig amount dest a', moveFunds a pk' sig amount dest ≠ .ok a') ∧
    (∀ sig act a', performAction a pk' sig act ≠ .ok a') := by
  constructor
  · intro sig amount dest a' hm
    exact (moveFunds_ok hm).2.1 (hid ▸ h)
  · intro sig act a' hp
    exact (performAction_ok hp).2.1 (hid ▸ h)

/-- `used` only grows. -/
theorem moveFunds_used_mono {a a' : PqAgent} {pk sig amount dest}
    (h : moveFunds a pk sig amount dest = .ok a') : ∀ k ∈ a.used, k ∈ a'.used := by
  intro k hk; simp [(moveFunds_ok h).2.2.2.2, hk]

/-! ### The mixer is a permutation of 32-bit words (kernel-checked, no `bv_decide`) -/

/-- `H` on `BitVec 32`. -/
def Hbv (x : BitVec 32) : BitVec 32 :=
  let x := x + 0x9E3779B9
  let x := x ^^^ (x >>> 16)
  let x := x * 0x85EBCA6B
  x ^^^ (x >>> 13)

/-- Explicit inverse: undo xorshift-13, multiply by `0x85EBCA6B⁻¹ mod 2³²`,
    undo xorshift-16, subtract the constant. -/
def Hinv (y : BitVec 32) : BitVec 32 :=
  let y := y ^^^ (y >>> 13) ^^^ (y >>> 26)
  let y := y * 0xA5CB9243
  let y := y ^^^ (y >>> 16)
  y - 0x9E3779B9

private theorem xs13_inv (x : BitVec 32) :
    (x ^^^ (x >>> 13)) ^^^ ((x ^^^ (x >>> 13)) >>> 13) ^^^ ((x ^^^ (x >>> 13)) >>> 26) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have e1 : x.getLsbD (13 + (13 + i)) = x.getLsbD (26 + i) := by congr 1; omega
  have e3 : x.getLsbD (13 + (26 + i)) = false := BitVec.getLsbD_of_ge x _ (by omega)
  simp only [e1, e3]
  cases x.getLsbD i <;> cases x.getLsbD (13 + i) <;> cases x.getLsbD (26 + i) <;> rfl

private theorem xs16_inv (x : BitVec 32) :
    (x ^^^ (x >>> 16)) ^^^ ((x ^^^ (x >>> 16)) >>> 16) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have e2 : x.getLsbD (16 + (16 + i)) = false := BitVec.getLsbD_of_ge x _ (by omega)
  rw [e2]
  cases x.getLsbD i <;> cases x.getLsbD (16 + i) <;> rfl

private theorem mul_inv (x : BitVec 32) : x * 0x85EBCA6B * 0xA5CB9243 = x := by
  rw [BitVec.mul_assoc]
  have : (0x85EBCA6B : BitVec 32) * 0xA5CB9243 = 1 := by decide
  rw [this]; exact BitVec.mul_one x

theorem Hinv_Hbv (x : BitVec 32) : Hinv (Hbv x) = x := by
  simp only [Hinv, Hbv]
  rw [xs13_inv, mul_inv, xs16_inv, BitVec.add_sub_cancel]

private theorem toNat_xs (a : BitVec 32) (k : Nat) :
    (a ^^^ (a >>> k)).toNat = a.toNat ^^^ (a.toNat >>> k) := by
  rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight]

theorem H_eq_Hbv (x : Nat) (hx : x < modulus) : H x = (Hbv (BitVec.ofNat 32 x)).toNat := by
  simp only [Hbv]
  rw [toNat_xs, BitVec.toNat_mul, toNat_xs, BitVec.toNat_add, BitVec.toNat_ofNat]
  have c1 : (0x9E3779B9 : BitVec 32).toNat = 0x9E3779B9 := rfl
  have c2 : (0x85EBCA6B : BitVec 32).toNat = 0x85EBCA6B := rfl
  have hx' : x < 2 ^ 32 := hx
  rw [c1, c2, Nat.mod_eq_of_lt hx']
  rfl

/-- The mixer is injective on 32-bit words. This is the *negative* security
    fact: the toy chain hash is invertible (`Hinv`), so the model claims no
    unforgeability. Kernel-checked (axioms: `propext`, `Quot.sound`). -/
theorem H_injective_on_words (x y : Nat) (hx : x < modulus) (hy : y < modulus)
    (h : H x = H y) : x = y := by
  rw [H_eq_Hbv x hx, H_eq_Hbv y hy] at h
  have := congrArg Hinv (BitVec.eq_of_toNat_eq h)
  rw [Hinv_Hbv, Hinv_Hbv] at this
  have h2 := congrArg BitVec.toNat this
  simp only [BitVec.toNat_ofNat] at h2
  have hx' : x < 2 ^ 32 := hx
  have hy' : y < 2 ^ 32 := hy
  rwa [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h2

theorem H_lt (x : Nat) : H x < modulus := by
  unfold H modulus
  have h1 : (((x + 0x9E3779B9) % 4294967296) ^^^ (((x + 0x9E3779B9) % 4294967296) >>> 16)) *
      0x85EBCA6B % 4294967296 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  exact Nat.xor_lt_two_pow h1 (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h1)

theorem hashN_lt (n x : Nat) (hn : 1 ≤ n) : hashN n x < modulus := by
  cases n with
  | zero => omega
  | succ k => exact H_lt _

theorem hashN_injective_on_words (n x y : Nat) (hx : x < modulus) (hy : y < modulus)
    (h : hashN n x = hashN n y) : x = y := by
  induction n with
  | zero => simpa [hashN] using h
  | succ k ih =>
    apply ih
    cases k with
    | zero => simpa [hashN] using H_injective_on_words _ _ hx hy h
    | succ j => exact H_injective_on_words _ _ (hashN_lt _ _ (by omega)) (hashN_lt _ _ (by omega)) h

/-- **Forgery reduction.** If a valid message `m` was
    signed honestly with `sk`, and some signature verifies for a different
    valid message `m'` under `toPublic sk`, then at some position `i` the
    forged entry is a `k ≥ 1`-step chain preimage of the honest entry. With a
    one-way hash this is the hard problem; with this toy mixer it is not. -/
theorem forgery_needs_chain_preimage (sk : SecretKey) (m m' : List Nat) (forged : List Nat)
    (hk : sk.chains.length = 5) (hm : ValidMsg m) (hm' : ValidMsg m') (hne : m ≠ m')
    (hv : verifyChains (toPublic sk).chains forged (allDigits m') = true) :
    ∃ i k, ∃ (h1 : i < forged.length) (h2 : i < (signKey sk m).length),
      1 ≤ k ∧ hashN k forged[i] = (signKey sk m)[i] := by
  obtain ⟨i, hi5, h1, h2, hlt⟩ := checksum_domination hm hm' hne
  obtain ⟨hlD, hdD⟩ := allDigits_valid hm
  obtain ⟨hlD', hdD'⟩ := allDigits_valid hm'
  obtain ⟨lp, ls, hsound⟩ := verifyChains_sound _ _ _ hv
  have hpl : (toPublic sk).chains.length = 5 := by simp [toPublic, publicChains, hk]
  have hfl : forged.length = 5 := by omega
  have hsl : (signKey sk m).length = 5 := by simp [signKey, signChains, hk, hlD]
  have hik : i < sk.chains.length := by omega
  obtain ⟨_, hfh⟩ := hsound i (by omega) (by omega) (by omega)
  -- name the two digits
  generalize hd' : (allDigits m')[i] = d' at hlt hfh
  generalize hd : (allDigits m)[i] = d at hlt
  have hd15 : d < 16 := hd ▸ hdD _ (List.getElem_mem _)
  have hpk : (toPublic sk).chains[i]'(by omega) = hashN 15 (sk.chains[i]) := by
    simp [toPublic, publicChains, publicChain, chainEnd]
  have hsig : (signKey sk m)[i]'(by omega) = hashN d (sk.chains[i]) := by
    simp [signKey, signChains, hd]
  rw [hpk] at hfh
  refine ⟨i, d - d', by omega, by omega, by omega, ?_⟩
  rw [hsig]
  have e1 : chainEnd - d' = (15 - d) + (d - d') := by unfold chainEnd; omega
  have e2 : hashN 15 (sk.chains[i]) = hashN (15 - d) (hashN d (sk.chains[i])) := by
    rw [← hashN_add]; congr 1; omega
  rw [e1, hashN_add, e2] at hfh
  exact hashN_injective_on_words _ _ _ (hashN_lt _ _ (by omega)) (hashN_lt _ _ (by omega)) hfh

end Metaplex.Winternitz
