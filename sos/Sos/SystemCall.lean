import Sos.Specs

/-!
# lean-svm's `systemTransfer`, proven against the System program's `Transfer`

`systemTransfer_ok` follows lean-svm's `systemTransfer` byte by byte (the 200-byte frame it builds: the
instruction, two metas, two infos, `[2u32, lamports]`), then the invocation. Under `SystemTransferSpec` (which
`sos_systemTransfer` discharges for `sosHandler`) the result is `LamportsMoved`: the System program's checks held,
exactly `lamports` moved from `from` to `to`, and no other byte changed but the helper's stack.

SolanaOS Kit addition (not in lean-solana-kit); the frame proof follows the kit's `systemAllocateSigned_ok`.
-/

namespace Sos.Cpi
open LeanSVM LeanSVM.CPI Kit

/-- What a successful System transfer did, seen from before it. -/
def LamportsMoved (s s' : SvmState) (lo hi : UInt64) (src dst : AccountView) (amt : UInt64) : Prop :=
  amt.toNat ≤ (s.readU64 (src + 72)).toNat ∧
  (s'.readU64 (src + 72)).toNat = (s.readU64 (src + 72)).toNat - amt.toNat ∧
  (s'.readU64 (dst + 72)).toNat = (s.readU64 (dst + 72)).toNat + amt.toNat ∧
  s.mem (src + 2) ≠ 0 ∧ s.mem (dst + 2) ≠ 0 ∧
  (∀ x : UInt64, x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat → Outside x (src + 72) → Outside x (dst + 72) →
    s'.mem x = s.mem x)

theorem lamports_writable {m' : Mem} {infos : List CpiAccountInfo} {i : CpiAccountInfo} (hi : i ∈ infos)
    (hw : i.isWritable = true) {k : UInt64} (hk : k < 8) : cpiAddrWritable m' infos (i.lamportsPtr + k) = true := by
  unfold cpiAddrWritable; rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
  unfold cpiAccountWritable
  have e : i.lamportsPtr + k - i.lamportsPtr = k := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false, e, hk, decide_true, Bool.true_or]


set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem invoke_systemTransfer {s t s1 : SvmState} {sys src dst : AccountView} {b amt : UInt64}
    (hT : SystemTransferSpec s.cpiHandler) (tH : t.cpiHandler = s.cpiHandler)
    (heq : sysInvokeSignedC b (b + 72) 2 0 0 t = .ok 0 s1)
    (hsys : AboveStack s.stackSp sys) (hsrc : AboveStack s.stackSp src) (hdst : AboveStack s.stackSp dst)
    (frT : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x)
    (r0 : t.readU64 b = sys + 8) (r24 : t.readU64 (b + 24) = b + 184) (r32 : t.readU64 (b + 32) = 12)
    (r188 : t.readU64 (b + 188) = amt)
    (m184 : t.mem (b + 184) = 2 ∧ t.mem (b + 185) = 0 ∧ t.mem (b + 186) = 0 ∧ t.mem (b + 187) = 0)
    (r80 : t.readU64 (b + 80) = src + 72) (r136 : t.readU64 (b + 136) = dst + 72)
    (m121 : t.mem (b + 121) = s.mem (src + 2)) (m177 : t.mem (b + 177) = s.mem (dst + 2))
    (hkey : key s (sys + 8) = SYSTEM) (hap : Kit.Apart (src + 72) (dst + 72)) :
    LamportsMoved s s1 b s.stackSp src dst amt ∧ s1.stackSp = t.stackSp ∧ s1.cpiHandler = s.cpiHandler := by
  have F : ∀ c v : UInt64, t.readU64 (b + c) = v → memReadU64 t.mem (b + c) = v := fun _ _ e => e
  have hinv : (decodeCpiInvocation t.mem b (b + 72) 2 0 0).infos = decodeCpiInfos t.mem (b + 72) 2 := rfl
  simp only [decodeCpiInfos, UInt64.add_assoc, UInt64.reduceAdd, Nat.reduceAdd] at hinv
  obtain ⟨h0, hs1⟩ := sysInvoke_ran heq
  have hT' : SystemTransferSpec t.cpiHandler := by rw [tH]; exact hT
  have hd : (decodeCpiInvocation t.mem b (b + 72) 2 0 0).dataPtr = b + 184 := by
    show memReadU64 t.mem (b + 24) = _; rw [F _ _ r24]
  obtain ⟨hc, hm⟩ := hT' t.mem _ _ _ [] (by
      show key t (memReadU64 t.mem b) = _
      rw [show memReadU64 t.mem b = t.readU64 b from rfl, r0, ← hkey]; unfold key
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rw [frame_word frT (by have := hsys.add 8 (by decide); omega),
        frame_word frT (by have := hsys.add 16 (by decide); omega),
        frame_word frT (by have := hsys.add 24 (by decide); omega),
        frame_word frT (by have := hsys.add 32 (by decide); omega)])
    (by show 12 ≤ memReadU64 t.mem (b + 32); rw [F _ _ r32]; decide)
    (by
      rw [hd]; unfold memReadU32
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rw [m184.1, m184.2.1, m184.2.2.1, m184.2.2.2]; decide)
    hinv (by simpa using h0)
  rw [hd] at hc hm; simp only [UInt64.add_assoc, UInt64.reduceAdd] at hc hm
  have hamt : Kit.rd t.mem (b + 188) = amt := r188
  rw [hamt] at hc hm
  obtain ⟨w0, w1, -, hle, hov, -⟩ := hc
  have e80 : memReadU64 t.mem (b + 80) = src + 72 := r80
  have e136 : memReadU64 t.mem (b + 136) = dst + 72 := r136
  simp only [e80, e136] at w0 w1 hle hov hm hinv
  rw [m121] at w0; rw [m177] at w1
  have fws : t.readU64 (src + 72) = s.readU64 (src + 72) := frame_word frT (by have := hsrc.add 72 (by decide); omega)
  have fwd : t.readU64 (dst + 72) = s.readU64 (dst + 72) := frame_word frT (by have := hdst.add 72 (by decide); omega)
  have hle' : amt.toNat ≤ (s.readU64 (src + 72)).toNat := by rw [← fws]; exact hle
  have hov' : (s.readU64 (dst + 72)).toNat + amt.toNat < 2 ^ 64 := by rw [← fwd]; exact hov
  generalize hI : (decodeCpiInvocation t.mem b (b + 72) 2 0 0) = I at hinv hm
  have mem0 : ∃ i ∈ I.infos, i.lamportsPtr = src + 72 ∧ i.isWritable = true :=
    ⟨_, by rw [hinv]; exact List.mem_cons_self .., rfl, by show (t.mem (b + 121) != 0) = true; rw [m121]; exact w0⟩
  have mem1 : ∃ i ∈ I.infos, i.lamportsPtr = dst + 72 ∧ i.isWritable = true :=
    ⟨_, by rw [hinv]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, by show (t.mem (b + 177) != 0) = true; rw [m177]; exact w1⟩
  obtain ⟨i0, hi0, l0, ww0⟩ := mem0
  obtain ⟨i1, hi1, l1, ww1⟩ := mem1
  obtain ⟨v1, v2, fr⟩ := sysInvoke_twoWords heq (p1 := src + 72) (p2 := dst + 72)
    (v1 := Kit.rd t.mem (src + 72) - amt) (v2 := Kit.rd t.mem (dst + 72) + amt) (by rw [hI, hm]; rfl)
    (fun k hk => by rw [hI, ← l0]; exact lamports_writable hi0 ww0 hk)
    (fun k hk => by rw [hI, ← l1]; exact lamports_writable hi1 ww1 hk) hap
  have rd' : ∀ p, Kit.rd t.mem p = t.readU64 p := fun _ => rfl
  rw [rd', fws] at v1; rw [rd', fwd] at v2
  refine ⟨⟨hle', ?_, ?_, by simpa using w0, by simpa using w1, fun x hx h1 h2 => (fr x h1 h2).trans (frT x hx)⟩,
    by rw [hs1], by rw [hs1]; exact tH⟩
  · rw [v1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle')]
  · rw [v2, UInt64.toNat_add]; simp; omega

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem systemTransfer_ok {sys src dst : AccountView} {amt : UInt64} {s s' : SvmState} {u : Unit}
    (hsp : 200 ≤ s.stackSp.toNat)
    (hsys : AboveStack s.stackSp sys) (hsrc : AboveStack s.stackSp src) (hdst : AboveStack s.stackSp dst)
    (hT : SystemTransferSpec s.cpiHandler) (hkey : key s (sys + 8) = SYSTEM)
    (hap : Kit.Apart (src + 72) (dst + 72))
    (h : systemTransfer sys src dst amt s = .ok u s') :
    LamportsMoved s s' (s.stackSp - 200) s.stackSp src dst amt ∧
      s'.stackSp = s.stackSp - 200 ∧ s'.cpiHandler = s.cpiHandler := by
  have hbN : (s.stackSp - 200).toNat + 200 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 200).toNat + 200 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 200).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hsys; omega
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 200).toNat ∨ (s.stackSp - 200).toNat + 200 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  obtain ⟨hs80, hs80'⟩ := fact _ hsrc 80 (by decide)
  obtain ⟨hd80, hd80'⟩ := fact _ hdst 80 (by decide)
  have xs1 := hx _ hsrc 1 (by decide); have xs2 := hx _ hsrc 2 (by decide); have xs3 := hx _ hsrc 3 (by decide)
  have xd1 := hx _ hdst 1 (by decide); have xd2 := hx _ hdst 2 (by decide); have xd3 := hx _ hdst 3 (by decide)
  unfold systemTransfer writeMeta writeAccountInfo writeInstruction storeU64 storeU8 storeU32 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  generalize hb : s.stackSp - 200 = b at h hbN hbR hs80 hs80' hd80 hd80' xs1 xs2 xs3 xd1 xd2 xd3 ⊢
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    first
    | (simp only [rawStoreU64, rawStoreU8, rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
    | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
       obtain ⟨hv, rfl⟩ := h1
       simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, rd_w32_above, m_w64_out, m_w8_out, m_w32_out,
         readU64_setStackSp] at hv
       subst hv)
  obtain ⟨rc, s1, heq, h⟩ := bind_ok h
  have hrc : rc = 0 := by
    by_cases h0 : rc = 0
    · exact h0
    · simp [require_apply, h0] at h
  subst hrc
  simp [require_apply] at h
  subst h
  obtain ⟨t, ht, heq⟩ : ∃ t : SvmState, t = _ ∧ sysInvokeSignedC b (b + 72) 2 0 0 t = .ok 0 s1 :=
    ⟨_, rfl, heq⟩
  have tH : t.cpiHandler = s.cpiHandler := by rw [ht]; simp only [cpiHandler_writeU64, cpiHandler_writeU8,
    cpiHandler_writeU32]
  have tS : t.stackSp = b := by rw [ht]; simp only [stackSp_writeU64, stackSp_writeU8, stackSp_writeU32]
  have frT : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x := by
    intro x hx; rw [← hbN] at hx; rw [ht]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
  have F : ∀ c v : UInt64, t.readU64 (b + c) = v → memReadU64 t.mem (b + c) = v := fun _ _ e => e
  have r0 : t.readU64 (b + 0) = sys + 8 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [UInt64.add_zero] at r0
  have r24 : t.readU64 (b + 24) = b + 184 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r32 : t.readU64 (b + 32) = 12 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r188 : t.readU64 (b + 188) = amt := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have m184 : t.mem (b + 184) = 2 ∧ t.mem (b + 185) = 0 ∧ t.mem (b + 186) = 0 ∧ t.mem (b + 187) = 0 := by
    rw [ht]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3];
       decide)
  have r80 : t.readU64 (b + 80) = src + 72 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r136 : t.readU64 (b + 136) = dst + 72 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have m121 : t.mem (b + 121) = s.mem (src + 2) := by
    rw [ht]; simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, mem_writeU8_self]
  have m177 : t.mem (b + 177) = s.mem (dst + 2) := by
    rw [ht]; simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, mem_writeU8_self]
  obtain ⟨L, h2, h3⟩ := invoke_systemTransfer hT tH heq hsys hsrc hdst frT r0 r24 r32 r188 m184 r80 r136 m121 m177 hkey hap
  exact ⟨L, by rw [h2]; exact tS, h3⟩

/-- The program account is the System program (id all zero). -/
@[noinline] def checkSystemProg (p : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr p
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3) == 0) Err.incorrectProgramId

theorem checkSystemProg_ok {p : AccountView} {s s' : SvmState} {u : Unit} (h : checkSystemProg p s = .ok u s') :
    key s (p + 8) = SYSTEM ∧ s' = s := by
  unfold checkSystemProg loadU64 AccountView.keyPtr at h
  simp only [bind_apply, rawLoadU64_apply, require_apply] at h
  split at h
  · rename_i hc; cases h
    simp only [beq_iff_eq, UInt64.or_eq_zero_iff] at hc
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
    refine ⟨?_, rfl⟩
    unfold key SYSTEM; simp only [ABI.accKeyOffset, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero] at *
    rw [h0, h1, h2, h3]
  · cases h

end Sos.Cpi
