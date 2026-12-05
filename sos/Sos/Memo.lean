import Sos.SystemCall

/-!
# SPL Memo through `sol_invoke_signed_c`, proven

`memoSigned memoProg signer data len` calls SPL Memo with the `len` bytes at `data`, the account `signer` named
as signer (Memo v2 requires every named account to sign). `memo_ok` follows it byte by byte (a 112-byte frame:
the instruction, one meta, one info) and shows, under `MemoSpec` (discharged for `sosHandler` by `sos_memo`):

* the memo bytes are UTF-8;
* no byte outside the helper's own stack frame changed (a memo writes no account);
* under Agave's signer rule (`AgaveSigners`, discharged by `sos_agaveSigners`), the signer's key is one the
  caller holds as signer: no seeds are passed, so it cannot be a derived address.

`checkMemoProg` pins the program to Memo v2; `checkMemo1Prog` to the legacy v1.

SolanaOS Kit addition (not in lean-solana-kit).
-/

namespace Sos.Cpi
open LeanSVM LeanSVM.CPI Kit

/-- Write a memo: SPL Memo invoked with `len` bytes at `data`, `signer` named (and required) as signer. -/
@[noinline] def memoSigned (memoProg signer : AccountView) (data len : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 112
  let metas := buf + 40
  let infos := buf + 56
  writeMeta metas signer 0 1
  writeAccountInfo infos signer
  writeInstruction buf (AccountView.keyPtr memoProg) metas 1 data len
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

@[noinline] def checkMemoProg (p : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr p
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == 0x062129995a534a05 && w1 == 0x7c38da6071e8244d &&
                   w2 == 0x81bb92bcddb5357c && w3 == 0x8d44054140a81fe4) Err.incorrectProgramId

@[noinline] def checkMemo1Prog (p : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr p
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == 0x82c85df850534a05 && w1 == 0x298a787256a514d6 &&
                   w2 == 0x06a6d0abab1edf6d && w3 == 0xa0f6eef432498878) Err.incorrectProgramId

theorem checkMemoProg_ok {p : AccountView} {s s' : SvmState} {u : Unit} (h : checkMemoProg p s = .ok u s') :
    key s (p + 8) = MEMO ∧ s' = s := by
  unfold checkMemoProg loadU64 AccountView.keyPtr at h
  simp only [bind_apply, rawLoadU64_apply, require_apply] at h
  split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
    refine ⟨?_, rfl⟩
    unfold key MEMO; rw [← h0, ← h1, ← h2, ← h3]; simp [ABI.accKeyOffset]
  · cases h

theorem checkMemo1Prog_ok {p : AccountView} {s s' : SvmState} {u : Unit} (h : checkMemo1Prog p s = .ok u s') :
    key s (p + 8) = MEMO1 ∧ s' = s := by
  unfold checkMemo1Prog loadU64 AccountView.keyPtr at h
  simp only [bind_apply, rawLoadU64_apply, require_apply] at h
  split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
    refine ⟨?_, rfl⟩
    unfold key MEMO1; rw [← h0, ← h1, ← h2, ← h3]; simp [ABI.accKeyOffset]
  · cases h

theorem spec_bytes_frame {s t : SvmState} {b sp a : UInt64} {n : Nat}
    (frame : ∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → t.mem x = s.mem x)
    (ha : sp.toNat ≤ a.toNat ∧ a.toNat + n < 2 ^ 64) : Spec.bytesAt t.mem a n = Spec.bytesAt s.mem a n := by
  unfold Spec.bytesAt
  apply List.map_congr_left; intro i hi
  simp only [List.mem_range] at hi
  apply frame; right
  rw [UInt64.toNat_add]; simp; omega

/-- What a memo call does, seen from its frame. -/
theorem invoke_memo {s t s1 : SvmState} {mp sg : AccountView} {b data len : UInt64} {K : Key4} {v2 : Bool}
    (hT : MemoSpec s.cpiHandler K v2) (tH : t.cpiHandler = s.cpiHandler)
    (heq : sysInvokeSignedC b (b + 56) 1 0 0 t = .ok 0 s1)
    (hmp : AboveStack s.stackSp mp) (hdat : s.stackSp.toNat ≤ data.toNat ∧ data.toNat + len.toNat < 2 ^ 64)
    (frT : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x)
    (r0 : t.readU64 b = mp + 8) (r8 : t.readU64 (b + 8) = b + 40) (r16 : t.readU64 (b + 16) = 1)
    (r24 : t.readU64 (b + 24) = data) (r32 : t.readU64 (b + 32) = len)
    (r40 : t.readU64 (b + 40) = sg + 8) (m49 : t.mem (b + 49) = 1)
    (hkey : key s (mp + 8) = K) :
    utf8 (Spec.bytesAt s.mem data len.toNat) ∧ s1.mem = t.mem ∧ s1.stackSp = t.stackSp ∧
      s1.cpiHandler = s.cpiHandler ∧
      (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid → cs (bytesAt t.mem (sg + 8) 32)) := by
  have F : ∀ c v : UInt64, t.readU64 (b + c) = v → memReadU64 t.mem (b + c) = v := fun _ _ e => e
  obtain ⟨h0, hs1⟩ := sysInvoke_ran heq
  have hT' : MemoSpec t.cpiHandler K v2 := by rw [tH]; exact hT
  obtain ⟨hu, -, hm⟩ := hT' t.mem (decodeCpiInvocation t.mem b (b + 56) 1 0 0) (by
      show key t (memReadU64 t.mem b) = _
      rw [show memReadU64 t.mem b = t.readU64 b from rfl, r0, ← hkey]; unfold key
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rw [frame_word frT (by have := hmp.add 8 (by decide); omega),
        frame_word frT (by have := hmp.add 16 (by decide); omega),
        frame_word frT (by have := hmp.add 24 (by decide); omega),
        frame_word frT (by have := hmp.add 32 (by decide); omega)]) (by simpa using h0)
  have hd : (decodeCpiInvocation t.mem b (b + 56) 1 0 0).dataPtr = data := F _ _ r24
  have hl : (decodeCpiInvocation t.mem b (b + 56) 1 0 0).dataLen = len := F _ _ r32
  rw [hd, hl, spec_bytes_frame frT hdat] at hu
  have hmem : s1.mem = t.mem := by
    rw [hs1]; funext a; dsimp only; rw [hm]; split <;> rfl
  refine ⟨hu, hmem, by rw [hs1], by rw [hs1]; exact tH, fun cs pid hA => ?_⟩
  refine Classical.byContradiction fun hns => ?_
  obtain ⟨g, hg, -⟩ := sysInvokeSignedC_signer_derived (s := t) (by rw [tH]; exact hA) heq (by
      show _ ∈ List.map _ (List.filter _ (decodeMetas t.mem (memReadU64 t.mem (b + 8))
        (memReadU64 t.mem (b + 16)).toNat))
      rw [F _ _ r8, F _ _ r16]
      let m0 : Meta := ⟨t.readU64 (b + 40), t.mem (b + 40 + 8) != 0, t.mem (b + 40 + 9) != 0⟩
      have hm0 : m0 ∈ decodeMetas t.mem (b + 40) (1 : UInt64).toNat := by
        show m0 ∈ decodeMetas t.mem _ 1
        simp only [decodeMetas, List.mem_cons]; left; rfl
      have hs : m0.isSigner = true := by
        show (t.mem (b + 40 + 9) != 0) = true
        simp only [UInt64.add_assoc, UInt64.reduceAdd]; rw [m49]; decide
      have hk : bytesAt t.mem m0.keyPtr 32 = bytesAt t.mem (sg + 8) 32 := by
        show bytesAt t.mem (t.readU64 (b + 40)) 32 = _; rw [r40]
      exact List.mem_map.mpr ⟨m0, List.mem_filter.mpr ⟨hm0, hs⟩, hk⟩) hns
  simp [decodeSeeds] at hg

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- `memoSigned` under the memo program's spec: UTF-8 bytes, no write outside its 112 bytes of stack, and the
signer's key held by the caller as signer (under Agave's rule). -/
theorem memoSigned_ok {mp sg : AccountView} {data len : UInt64} {s s' : SvmState} {u : Unit} {K : Key4} {v2 : Bool}
    (hsp : 112 ≤ s.stackSp.toNat) (hmp : AboveStack s.stackSp mp) (hsg : AboveStack s.stackSp sg)
    (hdat : s.stackSp.toNat ≤ data.toNat ∧ data.toNat + len.toNat < 2 ^ 64)
    (hT : MemoSpec s.cpiHandler K v2) (hkey : key s (mp + 8) = K)
    (h : memoSigned mp sg data len s = .ok u s') :
    utf8 (Spec.bytesAt s.mem data len.toNat) ∧
    (∀ x : UInt64, x.toNat < (s.stackSp - 112).toNat ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    s'.stackSp = s.stackSp - 112 ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid → cs (bytesAt s.mem (sg + 8) 32)) := by
  have hbN : (s.stackSp - 112).toNat + 112 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 112).toNat + 112 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 112).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hmp; omega
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 112).toNat ∨ (s.stackSp - 112).toNat + 112 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  obtain ⟨hs80, hs80'⟩ := fact _ hsg 80 (by decide)
  have xs1 := hx _ hsg 1 (by decide); have xs2 := hx _ hsg 2 (by decide); have xs3 := hx _ hsg 3 (by decide)
  unfold memoSigned writeMeta writeAccountInfo writeInstruction storeU64 storeU8 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  generalize hb : s.stackSp - 112 = b at h hbN hbR hs80 hs80' xs1 xs2 xs3 ⊢
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    first
    | (simp only [rawStoreU64, rawStoreU8, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
    | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
       obtain ⟨hv, rfl⟩ := h1
       simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, m_w64_out, m_w8_out,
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
  obtain ⟨t, ht, heq⟩ : ∃ t : SvmState, t = _ ∧ sysInvokeSignedC b (b + 56) 1 0 0 t = .ok 0 s1 :=
    ⟨_, rfl, heq⟩
  have tH : t.cpiHandler = s.cpiHandler := by rw [ht]; simp only [cpiHandler_writeU64, cpiHandler_writeU8]
  have tS : t.stackSp = b := by rw [ht]; simp only [stackSp_writeU64, stackSp_writeU8]
  have frT : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x := by
    intro x hx; rw [← hbN] at hx; rw [ht]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out]
  have r0 : t.readU64 (b + 0) = mp + 8 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off]
  rw [UInt64.add_zero] at r0
  have r8 : t.readU64 (b + 8) = b + 40 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off]
  have r16 : t.readU64 (b + 16) = 1 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off]
  have r24 : t.readU64 (b + 24) = data := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off]
  have r32 : t.readU64 (b + 32) = len := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off]
  have r40 : t.readU64 (b + 40) = sg + 8 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off]
  have m49 : t.mem (b + 49) = 1 := by
    rw [ht]; simp (disch := frame_disch) only [m_w64_off, m_w8_off, mem_writeU8_self]
  obtain ⟨hu, hm, hs, hh, hsig⟩ := invoke_memo hT tH heq hmp hdat frT r0 r8 r16 r24 r32 r40 m49 hkey
  have hk : bytesAt t.mem (sg + 8) 32 = bytesAt s.mem (sg + 8) 32 :=
    frame_bytes frT (by have := hsg.add 8 (by decide); omega)
  refine ⟨hu, fun x hx => by rw [hm]; exact frT x hx, by rw [hs, tS], hh, fun cs pid hA => hk ▸ hsig cs pid hA⟩

/-- A memo through SPL Memo v2, the program checked. -/
@[inline] def memo (memoProg signer : AccountView) (data len : UInt64) : SolanaM Unit := do
  checkMemoProg memoProg
  memoSigned memoProg signer data len

/-- The same through the legacy SPL Memo v1. -/
@[inline] def memoV1 (memoProg signer : AccountView) (data len : UInt64) : SolanaM Unit := do
  checkMemo1Prog memoProg
  memoSigned memoProg signer data len

theorem memo_ok {mp sg : AccountView} {data len : UInt64} {s s' : SvmState} {u : Unit}
    (hsp : 112 ≤ s.stackSp.toNat) (hmp : AboveStack s.stackSp mp) (hsg : AboveStack s.stackSp sg)
    (hdat : s.stackSp.toNat ≤ data.toNat ∧ data.toNat + len.toNat < 2 ^ 64)
    (hT : MemoSpec s.cpiHandler MEMO true) (h : memo mp sg data len s = .ok u s') :
    utf8 (Spec.bytesAt s.mem data len.toNat) ∧
    (∀ x : UInt64, x.toNat < (s.stackSp - 112).toNat ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    s'.stackSp = s.stackSp - 112 ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid → cs (bytesAt s.mem (sg + 8) 32)) := by
  unfold memo at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hk, hs⟩ := checkMemoProg_ok h1
  rw [hs] at h2
  exact memoSigned_ok hsp hmp hsg hdat hT hk h2

/-- With our handler model: nothing assumed about the memo program. -/
theorem memo_ok_sos {pid : ByteArray} {cs : List ByteArray} {mp sg : AccountView} {data len : UInt64}
    {s s' : SvmState} {u : Unit} (hH : s.cpiHandler = sosHandler pid cs)
    (hsp : 112 ≤ s.stackSp.toNat) (hmp : AboveStack s.stackSp mp) (hsg : AboveStack s.stackSp sg)
    (hdat : s.stackSp.toNat ≤ data.toNat ∧ data.toNat + len.toNat < 2 ^ 64)
    (h : memo mp sg data len s = .ok u s') :
    utf8 (Spec.bytesAt s.mem data len.toNat) ∧
    (∀ x : UInt64, x.toNat < (s.stackSp - 112).toNat ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    bytesAt s.mem (sg + 8) 32 ∈ cs := by
  obtain ⟨hu, fr, -, -, hsig⟩ := memo_ok hsp hmp hsg hdat (hH ▸ sos_memo pid cs) h
  exact ⟨hu, fr, hsig (· ∈ cs) pid (hH ▸ sos_agaveSigners pid cs)⟩

end Sos.Cpi
