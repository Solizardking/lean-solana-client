import Sos.Handler

/-!
# The kit's handler hypotheses, discharged for `sosHandler`

lean-solana-kit and lean-amm prove what a program's token and system calls do *under hypotheses* about the
CPI handler. For `sosHandler` each is a theorem:

| hypothesis (lean-solana-kit `Kit`) | theorem here |
|---|---|
| `TransferCheckedSpec h TOKEN`, `TransferCheckedSpec h TOKEN22` | `sos_transferChecked` |
| `MintToSpec h TOKEN / TOKEN22` | `sos_mintTo` |
| `BurnSpec h TOKEN / TOKEN22` | `sos_burn` |
| `AllocateZeroSpec h` | `sos_allocateZero` |
| `AgaveSigners h (· ∈ cs) pid` | `sos_agaveSigners` |

and the three calls the kit has no spec for get one: `TokenTransferSpec` (SPL `Transfer`, 3),
`SystemTransferSpec` (System `Transfer`, 2), `CreateAccountSpec` (System `CreateAccount`, 0).
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Sos.Cpi
open LeanSVM

/-! ## Reading instruction data from the bytes -/

theorem toU_add (o k : Nat) : (o + k).toUInt64 = o.toUInt64 + k.toUInt64 := UInt64.ofNat_add o k

theorem bytesAt_length (m : Mem) (p : UInt64) (n : Nat) : (Spec.bytesAt m p n).length = n := by
  simp [Spec.bytesAt]

theorem lb_bytes {m : Mem} {p : UInt64} {n o : Nat} (h : o < n) : lb (Spec.bytesAt m p n) o = m (p + o.toUInt64) := by
  simp [lb, Spec.bytesAt, h]

theorem addk (p : UInt64) (o k : Nat) : p + (o + k).toUInt64 = p + o.toUInt64 + k.toUInt64 := by
  rw [toU_add, UInt64.add_assoc]

theorem le32_bytes {m : Mem} {p : UInt64} {n o : Nat} (h : o + 4 ≤ n) :
    le32 (Spec.bytesAt m p n) o = memReadU32 m (p + o.toUInt64) := by
  simp only [le32, memReadU32, lb_bytes (show o < n by omega), lb_bytes (show o + 1 < n by omega),
    lb_bytes (show o + 2 < n by omega), lb_bytes (show o + 3 < n by omega), addk p o]
  rfl

theorem le64_bytes {m : Mem} {p : UInt64} {n o : Nat} (h : o + 8 ≤ n) :
    le64 (Spec.bytesAt m p n) o = memReadU64 m (p + o.toUInt64) := by
  simp only [le64, memReadU64, le32_bytes (show o + 4 ≤ n by omega), le32_bytes (show o + 4 + 4 ≤ n by omega),
    addk p o 4]
  rfl

theorem keyOf_bytes (m : Mem) (p : UInt64) : keyOf (Spec.bytesAt m p 32) = Kit.key { mem := m } p := by
  simp only [keyOf, le64_bytes (show 0 + 8 ≤ 32 by omega), le64_bytes (show 8 + 8 ≤ 32 by omega),
    le64_bytes (show 16 + 8 ≤ 32 by omega), le64_bytes (show 24 + 8 ≤ 32 by omega), Kit.key]
  simp only [Nat.toUInt64, show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 8 = 8 from rfl,
    show UInt64.ofNat 16 = 16 from rfl, show UInt64.ofNat 24 = 24 from rfl, UInt64.add_zero]
  rfl

/-! ## Through the signer rule -/

theorem sos_ok {pid : ByteArray} {cs : List ByteArray} {mem : Mem} {inv : CpiInvocation}
    (hrc : (sosHandler pid cs mem inv).1 = 0) :
    signersOk pid cs mem inv = true ∧
    sosHandler pid cs mem inv = core (Kit.key { mem := mem } inv.progKeyPtr) (Kit.signerKeys mem inv) inv.metasLen.toNat
      (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) mem inv.infos := by
  unfold sosHandler at hrc ⊢
  split at hrc
  · rename_i hs; rw [if_pos hs, keyOf_bytes]; exact ⟨hs, rfl⟩
  · simp at hrc

theorem sos_agaveSigners (pid : ByteArray) (cs : List ByteArray) :
    Kit.AgaveSigners (sosHandler pid cs) (· ∈ cs) pid := by
  intro mem inv hrc k hk
  have hs := (sos_ok hrc).1
  simp only [signersOk, List.all_eq_true] at hs
  have := hs k hk
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at this
  rcases this with h | ⟨g, hg, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨g, hg, he⟩

theorem token_ne_system {K : Key4} (hK : K = TOKEN ∨ K = TOKEN22) : K ≠ SYSTEM := by
  rcases hK with rfl | rfl <;> decide

/-! ## SPL Token / Token-2022 -/

theorem sos_transferChecked (pid : ByteArray) (cs : List ByteArray) {K : Key4} (hK : K = TOKEN ∨ K = TOKEN22) :
    Kit.TransferCheckedSpec (sosHandler pid cs) K := by
  intro mem inv src mint dst auth rest hk hl hop hinf _ hrc
  obtain ⟨_, he⟩ := sos_ok hrc
  rw [he] at hrc ⊢
  have hl' : 10 ≤ inv.dataLen.toNat := by simpa [UInt64.le_iff_toNat_le] using hl
  have h0 : lb (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) 0 = 12 := by
    rw [lb_bytes (by omega)]; simpa using hop
  have ha := le64_bytes (m := mem) (p := inv.dataPtr) (o := 1) (show 1 + 8 ≤ inv.dataLen.toNat by omega)
  have hd := lb_bytes (m := mem) (p := inv.dataPtr) (o := 9) (show 9 < inv.dataLen.toNat by omega)
  simp only [core, hk, token_ne_system hK, hK, if_false, if_true, tokenCore, tcBr, ttBr, mtBr, bnBr, bytesAt_length, h0,
    show ¬ inv.dataLen.toNat < 1 by omega, show ¬ inv.dataLen.toNat < 10 by omega, hinf, ha, hd] at hrc ⊢
  split at hrc
  · rename_i hc
    rw [if_pos hc]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, -, -⟩ := hc
    exact ⟨c1, c2, c3, c4.trans (by rfl), c5, c6, c7, c8, c9, c10, rfl⟩
  · simp at hrc

theorem sos_mintTo (pid : ByteArray) (cs : List ByteArray) {K : Key4} (hK : K = TOKEN ∨ K = TOKEN22) :
    Kit.MintToSpec (sosHandler pid cs) K := by
  intro mem inv mint dst auth rest hk hl hop hinf hrc
  obtain ⟨_, he⟩ := sos_ok hrc
  rw [he] at hrc ⊢
  have hl' : 9 ≤ inv.dataLen.toNat := by simpa [UInt64.le_iff_toNat_le] using hl
  have h0 : lb (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) 0 = 7 := by
    rw [lb_bytes (by omega)]; simpa using hop
  have ha := le64_bytes (m := mem) (p := inv.dataPtr) (o := 1) (show 1 + 8 ≤ inv.dataLen.toNat by omega)
  simp only [core, hk, token_ne_system hK, hK, if_false, if_true, tokenCore, tcBr, ttBr, mtBr, bnBr, bytesAt_length, h0,
    show ¬ inv.dataLen.toNat < 1 by omega, show ¬ inv.dataLen.toNat < 9 by omega, hinf, ha] at hrc ⊢
  simp only [show ¬ ((7 : UInt8) = 12) by decide, show ¬ ((7 : UInt8) = 3) by decide, if_false, if_true] at hrc ⊢
  split at hrc
  · rename_i hc
    rw [if_pos hc]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -, -⟩ := hc
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl⟩
  · simp at hrc

theorem sos_burn (pid : ByteArray) (cs : List ByteArray) {K : Key4} (hK : K = TOKEN ∨ K = TOKEN22) :
    Kit.BurnSpec (sosHandler pid cs) K := by
  intro mem inv acct mint auth rest hk hl hop hinf hrc
  obtain ⟨_, he⟩ := sos_ok hrc
  rw [he] at hrc ⊢
  have hl' : 9 ≤ inv.dataLen.toNat := by simpa [UInt64.le_iff_toNat_le] using hl
  have h0 : lb (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) 0 = 8 := by
    rw [lb_bytes (by omega)]; simpa using hop
  have ha := le64_bytes (m := mem) (p := inv.dataPtr) (o := 1) (show 1 + 8 ≤ inv.dataLen.toNat by omega)
  simp only [core, hk, token_ne_system hK, hK, if_false, if_true, tokenCore, tcBr, ttBr, mtBr, bnBr, bytesAt_length, h0,
    show ¬ inv.dataLen.toNat < 1 by omega, show ¬ inv.dataLen.toNat < 9 by omega, hinf, ha] at hrc ⊢
  simp only [show ¬ ((8 : UInt8) = 12) by decide, show ¬ ((8 : UInt8) = 3) by decide,
    show ¬ ((8 : UInt8) = 7) by decide, if_false, if_true] at hrc ⊢
  split at hrc
  · rename_i hc
    rw [if_pos hc]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -, -⟩ := hc
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, rfl⟩
  · simp at hrc

/-! ## System program -/

theorem sos_allocateZero (pid : ByteArray) (cs : List ByteArray) : Kit.AllocateZeroSpec (sosHandler pid cs) := by
  intro mem inv acc rest hk hl h0 h1 h2 h3 hz hinf hrc x _
  obtain ⟨_, he⟩ := sos_ok hrc
  rw [he] at hrc ⊢
  have hl' : 12 ≤ inv.dataLen.toNat := by simpa [UInt64.le_iff_toNat_le] using hl
  have hop : le32 (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) 0 = 8 := by
    rw [le32_bytes (by omega)]
    simp only [memReadU32, Nat.toUInt64, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, h0, h1, h2, h3]
    decide
  have ha : le64 (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) 4 = 0 := by
    rw [le64_bytes (by omega)]; exact hz
  simp only [core, hk, show ((0, 0, 0, 0) : Key4) = SYSTEM from rfl, if_true, systemCore, stBr, caBr, alBr, bytesAt_length, hop,
    show ¬ inv.dataLen.toNat < 4 by omega, show ¬ inv.dataLen.toNat < 12 by omega, hinf, ha,
    show ¬ ((8 : UInt32) = 2) by decide, show ¬ ((8 : UInt32) = 0) by decide, if_false] at hrc ⊢
  split at hrc
  · rename_i hc; rw [if_pos hc]
  · simp at hrc

/-- What a successful System `Transfer` checked and did. -/
def SystemTransferDone (sk : List ByteArray) (mem : Mem) (inv : CpiInvocation) (src dst : CpiAccountInfo) (m' : Mem) :
    Prop :=
  stCond sk mem (Kit.rd mem (inv.dataPtr + 4)) src dst ∧
  m' = moveOut mem (Kit.rd mem (inv.dataPtr + 4)) src.lamportsPtr dst.lamportsPtr

def SystemTransferSpec (h : Mem → CpiInvocation → UInt64 × Mem) : Prop :=
  ∀ mem inv src dst rest, Kit.key { mem := mem } inv.progKeyPtr = SYSTEM → 12 ≤ inv.dataLen →
    memReadU32 mem inv.dataPtr = 2 → inv.infos = src :: dst :: rest → (h mem inv).1 = 0 →
    SystemTransferDone (Kit.signerKeys mem inv) mem inv src dst (h mem inv).2

theorem sos_systemTransfer (pid : ByteArray) (cs : List ByteArray) : SystemTransferSpec (sosHandler pid cs) := by
  intro mem inv src dst rest hk hl hop hinf hrc
  obtain ⟨_, he⟩ := sos_ok hrc
  rw [he] at hrc ⊢
  have hl' : 12 ≤ inv.dataLen.toNat := by simpa [UInt64.le_iff_toNat_le] using hl
  have h0 : le32 (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) 0 = 2 := by
    rw [le32_bytes (by omega)]; simpa using hop
  have ha := le64_bytes (m := mem) (p := inv.dataPtr) (o := 4) (show 4 + 8 ≤ inv.dataLen.toNat by omega)
  simp only [core, hk, if_true, systemCore, stBr, caBr, alBr, bytesAt_length, h0,
    show ¬ inv.dataLen.toNat < 4 by omega, show ¬ inv.dataLen.toNat < 12 by omega, hinf, ha, if_false,
    ↓reduceIte] at hrc ⊢
  split at hrc
  · rename_i hc; rw [if_pos hc]; exact ⟨hc, rfl⟩
  · simp at hrc

/-- What a successful SPL `Transfer` (3) checked and did. -/
def TokenTransferDone (sk : List ByteArray) (mem : Mem) (inv : CpiInvocation) (src dst auth : CpiAccountInfo) (m' : Mem) :
    Prop :=
  ttCond sk mem (Kit.rd mem (inv.dataPtr + 1)) src dst auth ∧
  m' = moveOut mem (Kit.rd mem (inv.dataPtr + 1)) (src.dataPtr + 64) (dst.dataPtr + 64)

def TokenTransferSpec (h : Mem → CpiInvocation → UInt64 × Mem) (K : Key4) : Prop :=
  ∀ mem inv src dst auth rest, Kit.key { mem := mem } inv.progKeyPtr = K → 9 ≤ inv.dataLen →
    mem inv.dataPtr = 3 → inv.infos = src :: dst :: auth :: rest → (h mem inv).1 = 0 →
    TokenTransferDone (Kit.signerKeys mem inv) mem inv src dst auth (h mem inv).2

theorem sos_tokenTransfer (pid : ByteArray) (cs : List ByteArray) {K : Key4} (hK : K = TOKEN ∨ K = TOKEN22) :
    TokenTransferSpec (sosHandler pid cs) K := by
  intro mem inv src dst auth rest hk hl hop hinf hrc
  obtain ⟨_, he⟩ := sos_ok hrc
  rw [he] at hrc ⊢
  have hl' : 9 ≤ inv.dataLen.toNat := by simpa [UInt64.le_iff_toNat_le] using hl
  have h0 : lb (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) 0 = 3 := by
    rw [lb_bytes (by omega)]; simpa using hop
  have ha := le64_bytes (m := mem) (p := inv.dataPtr) (o := 1) (show 1 + 8 ≤ inv.dataLen.toNat by omega)
  simp only [core, hk, token_ne_system hK, hK, if_false, if_true, tokenCore, tcBr, ttBr, mtBr, bnBr, bytesAt_length, h0,
    show ¬ inv.dataLen.toNat < 1 by omega, show ¬ inv.dataLen.toNat < 9 by omega, hinf, ha] at hrc ⊢
  simp only [show ¬ ((3 : UInt8) = 12) by decide, if_false, if_true] at hrc ⊢
  split at hrc
  · rename_i hc; rw [if_pos hc]; exact ⟨hc, rfl⟩
  · simp at hrc

/-- What a successful System `CreateAccount` (0) checked and did: the lamports moved to the new account, which
gets `space` zero bytes (its info's and its own length words set) and the owner given. -/
def CreateAccountDone (sk : List ByteArray) (mem : Mem) (inv : CpiInvocation) (fund new : CpiAccountInfo) (m' : Mem) :
    Prop :=
  caCond sk mem (Kit.rd mem (inv.dataPtr + 4)) (Kit.rd mem (inv.dataPtr + 12)) fund new ∧
  m' = Spec.M.wbytes (allocOut (moveOut mem (Kit.rd mem (inv.dataPtr + 4)) fund.lamportsPtr new.lamportsPtr)
      (Kit.rd mem (inv.dataPtr + 12)) new) new.ownerPtr (Spec.bytesAt mem (inv.dataPtr + 20) 32)

def CreateAccountSpec (h : Mem → CpiInvocation → UInt64 × Mem) : Prop :=
  ∀ mem inv fund new rest, Kit.key { mem := mem } inv.progKeyPtr = SYSTEM → 52 ≤ inv.dataLen →
    memReadU32 mem inv.dataPtr = 0 → inv.infos = fund :: new :: rest → (h mem inv).1 = 0 →
    CreateAccountDone (Kit.signerKeys mem inv) mem inv fund new (h mem inv).2

theorem owner_bytes {m : Mem} {p : UInt64} {n : Nat} (h : 52 ≤ n) :
    ((Spec.bytesAt m p n).drop 20).take 32 = Spec.bytesAt m (p + 20) 32 := by
  apply List.ext_getElem
  · simp [Spec.bytesAt]; omega
  · intro i h1 h2
    simp only [Spec.bytesAt, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [toU_add, UInt64.add_assoc]; rfl

theorem sos_createAccount (pid : ByteArray) (cs : List ByteArray) : CreateAccountSpec (sosHandler pid cs) := by
  intro mem inv fund new rest hk hl hop hinf hrc
  obtain ⟨_, he⟩ := sos_ok hrc
  rw [he] at hrc ⊢
  have hl' : 52 ≤ inv.dataLen.toNat := by simpa [UInt64.le_iff_toNat_le] using hl
  have h0 : le32 (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) 0 = 0 := by
    rw [le32_bytes (by omega)]; simpa using hop
  have ha := le64_bytes (m := mem) (p := inv.dataPtr) (o := 4) (show 4 + 8 ≤ inv.dataLen.toNat by omega)
  have hs := le64_bytes (m := mem) (p := inv.dataPtr) (o := 12) (show 12 + 8 ≤ inv.dataLen.toNat by omega)
  simp only [core, hk, if_true, systemCore, stBr, caBr, alBr, bytesAt_length, h0, show ¬ ((0 : UInt32) = 2) by decide,
    show ¬ inv.dataLen.toNat < 4 by omega, show ¬ inv.dataLen.toNat < 52 by omega, hinf, ha, hs,
    owner_bytes hl', if_false] at hrc ⊢
  split at hrc
  · rename_i hc; rw [if_pos hc]; exact ⟨hc, rfl⟩
  · simp at hrc

/-! ## SPL Memo -/

/-- SPL Memo, as a property of a call handler: a successful call to program `K` carried UTF-8 bytes; for v2,
every account the instruction names signed; and the call proposes no write at all. -/
def MemoSpec (h : Mem → CpiInvocation → UInt64 × Mem) (K : Key4) (v2 : Bool) : Prop :=
  ∀ mem inv, Kit.key { mem := mem } inv.progKeyPtr = K → (h mem inv).1 = 0 →
    utf8 (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) ∧
    (v2 = true → (Kit.signerKeys mem inv).length = inv.metasLen.toNat) ∧ (h mem inv).2 = mem

theorem sos_memo (pid : ByteArray) (cs : List ByteArray) : MemoSpec (sosHandler pid cs) MEMO true := by
  intro mem inv hk hrc
  obtain ⟨_, he⟩ := sos_ok hrc
  rw [he] at hrc ⊢
  simp only [core, hk, show MEMO ≠ SYSTEM by decide, show ¬ (MEMO = TOKEN ∨ MEMO = TOKEN22) by decide,
    if_false, if_true, memoCore] at hrc ⊢
  split at hrc
  · rename_i hc; rw [if_pos hc]; exact ⟨hc.1, fun _ => hc.2 rfl, rfl⟩
  · simp at hrc

theorem sos_memo1 (pid : ByteArray) (cs : List ByteArray) : MemoSpec (sosHandler pid cs) MEMO1 false := by
  intro mem inv hk hrc
  obtain ⟨_, he⟩ := sos_ok hrc
  rw [he] at hrc ⊢
  simp only [core, hk, show MEMO1 ≠ SYSTEM by decide, show ¬ (MEMO1 = TOKEN ∨ MEMO1 = TOKEN22) by decide,
    show MEMO1 ≠ MEMO by decide, if_false, if_true, memoCore] at hrc ⊢
  split at hrc
  · rename_i hc; rw [if_pos hc]; refine ⟨hc.1, ?_, rfl⟩; intro h; exact absurd h (by decide)
  · simp at hrc

end Sos.Cpi
