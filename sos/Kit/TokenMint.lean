import Kit.TokenCall

/-!
# Minting and burning tokens, as properties of the call handler, and through lean-svm's helpers

`MintToSpec` and `BurnSpec` are the token program's `MintTo` (opcode 7, infos `[mint, destination, authority]`)
and `Burn` (opcode 8, infos `[account, mint, authority]`) as hypotheses on the call handler, in the style of
`TransferCheckedSpec`: when the handler lets the call succeed, the token program's checks held (the accounts are
of the mint; for `MintTo` the mint's authority option is set and is the authority's key; for `Burn` the account's
owner is the authority's key; the amount fits) and its only effect is on the two words it changes: the mint's
supply (data bytes 36..44) and the account's balance (data bytes 64..72). lean-amm's `RefineRuntime.handler`
checks these executably before lean-svm's token model moves the same words.

`tokenMintToSigned_ok` and `tokenBurn_ok` follow lean-svm's helpers byte by byte, as `Kit.TokenCall` does for
`TransferChecked`, under the same layout assumptions.
-/

set_option linter.deprecated false

namespace Kit

open LeanSVM LeanSVM.CPI

/-! ## The specs -/

/-- What a successful `MintTo` checked and did. -/
def MintToDone (mem : Mem) (inv : CpiInvocation) (mint dst auth : CpiAccountInfo) (m' : Mem) : Prop :=
  bytesAt mem dst.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧
  bytesAt mem mint.dataPtr 4 = ⟨#[1, 0, 0, 0]⟩ ∧ bytesAt mem (mint.dataPtr + 4) 32 = bytesAt mem auth.keyPtr 32 ∧
  mint.isWritable = true ∧ dst.isWritable = true ∧ 82 ≤ mint.dataLen ∧ 165 ≤ dst.dataLen ∧
  (rd mem (mint.dataPtr + 36)).toNat + (rd mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
  (rd mem (dst.dataPtr + 64)).toNat + (rd mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
  m' = ((({ mem := mem } : SvmState).writeU64 (mint.dataPtr + 36)
        (rd mem (mint.dataPtr + 36) + rd mem (inv.dataPtr + 1))).writeU64 (dst.dataPtr + 64)
        (rd mem (dst.dataPtr + 64) + rd mem (inv.dataPtr + 1))).mem

def MintToSpec (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) :
    Prop :=
  ∀ mem inv mint dst auth rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 9 ≤ inv.dataLen → mem inv.dataPtr = 7 →
    inv.infos = mint :: dst :: auth :: rest → (h mem inv).1 = 0 →
    MintToDone mem inv mint dst auth (h mem inv).2

/-- What a successful `Burn` checked and did. -/
def BurnDone (mem : Mem) (inv : CpiInvocation) (acct mint auth : CpiAccountInfo) (m' : Mem) : Prop :=
  bytesAt mem acct.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧
  bytesAt mem (acct.dataPtr + 32) 32 = bytesAt mem auth.keyPtr 32 ∧
  acct.isWritable = true ∧ mint.isWritable = true ∧ 165 ≤ acct.dataLen ∧ 82 ≤ mint.dataLen ∧
  (rd mem (inv.dataPtr + 1)).toNat ≤ (rd mem (acct.dataPtr + 64)).toNat ∧
  (rd mem (inv.dataPtr + 1)).toNat ≤ (rd mem (mint.dataPtr + 36)).toNat ∧
  m' = ((({ mem := mem } : SvmState).writeU64 (acct.dataPtr + 64)
        (rd mem (acct.dataPtr + 64) - rd mem (inv.dataPtr + 1))).writeU64 (mint.dataPtr + 36)
        (rd mem (mint.dataPtr + 36) - rd mem (inv.dataPtr + 1))).mem

def BurnSpec (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  ∀ mem inv acct mint auth rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 9 ≤ inv.dataLen → mem inv.dataPtr = 8 →
    inv.infos = acct :: mint :: auth :: rest → (h mem inv).1 = 0 →
    BurnDone mem inv acct mint auth (h mem inv).2

/-! ## Through `sysInvokeSignedC` -/

/-- A call that succeeds ran the handler, which returned 0, and wrote back what it proposed where the caller may
write. -/
theorem sysInvoke_ran {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s') :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    (s.cpiHandler s.mem inv).1 = 0 ∧
    s' = { s with mem := fun a =>
      if cpiAddrWritable (s.cpiHandler s.mem inv).2 inv.infos a then (s.cpiHandler s.mem inv).2 a else s.mem a } := by
  unfold sysInvokeSignedC at h
  split at h
  · cases h
  · dsimp only at h ⊢
    split at h
    · rename_i hrc; simp only [SvmStep.ok.injEq] at h; rw [h.1] at hrc; simp at hrc
    · rename_i hrc
      simp only [SvmStep.ok.injEq] at h
      exact ⟨by simpa using hrc, h.2.symm⟩

/-- A field `off` bytes into a writable account's data, 8 bytes long and within its length, is written back. -/
theorem writable_field {m' : Mem} {info : CpiAccountInfo} {infos : List CpiAccountInfo} {off k : UInt64}
    (hin : info ∈ infos) (hw : info.isWritable = true) (hl : off.toNat + 8 ≤ info.dataLen.toNat)
    (hmax : info.dataLen ≤ 10485760) (hk : k < 8) :
    cpiAddrWritable m' infos (info.dataPtr + off + k) = true := by
  unfold cpiAddrWritable
  rw [List.any_eq_true]
  refine ⟨info, hin, ?_⟩
  unfold cpiAccountWritable
  have e : info.dataPtr + off + k - info.dataPtr = off + k := by
    rw [UInt64.add_assoc, UInt64.add_comm, UInt64.add_sub_cancel]
  simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false, e, Bool.or_eq_true, decide_eq_true_eq]
  right
  have hm := UInt64.le_iff_toNat_le.mp hmax
  have hk' := UInt64.lt_iff_toNat_lt.mp hk
  simp at hm hk'
  split
  · split <;> (simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.reduceToNat] at *; omega)
  · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega

/-- A call whose handler proposes exactly two word writes, both in the caller's writable fields, apart: the two
words read their new values, and no other byte changed. -/
theorem sysInvoke_twoWords {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    {p1 p2 v1 v2 : UInt64}
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hm : (s.cpiHandler s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)).2 =
      ((({ mem := s.mem } : SvmState).writeU64 p1 v1).writeU64 p2 v2).mem)
    (hw1 : ∀ k : UInt64, k < 8 → cpiAddrWritable
      (s.cpiHandler s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)).2
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen).infos (p1 + k) = true)
    (hw2 : ∀ k : UInt64, k < 8 → cpiAddrWritable
      (s.cpiHandler s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)).2
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen).infos (p2 + k) = true)
    (hap : Apart p1 p2) :
    s'.readU64 p1 = v1 ∧ s'.readU64 p2 = v2 ∧ ∀ x, Outside x p1 → Outside x p2 → s'.mem x = s.mem x := by
  obtain ⟨hd, ha, hb⟩ := hap
  obtain ⟨-, hs⟩ := sysInvoke_ran h
  subst hs
  refine ⟨?_, ?_, fun x hx1 hx2 => ?_⟩
  · rw [readU64_congr (s := ((({ mem := s.mem } : SvmState).writeU64 p1 v1).writeU64 p2 v2)) fun k hk => by
        show (if _ then _ else _) = _; rw [if_pos (hw1 k hk), hm]]
    exact (readU64_writeU64_disjoint _ _ _ _ hd.symm hb ha).trans (readU64_writeU64_same _ _ _)
  · rw [readU64_congr (s := ((({ mem := s.mem } : SvmState).writeU64 p1 v1).writeU64 p2 v2)) fun k hk => by
        show (if _ then _ else _) = _; rw [if_pos (hw2 k hk), hm]]
    exact readU64_writeU64_same _ _ _
  · show (if _ then _ else _) = _
    split
    · rw [hm, mem_writeU64_outside _ _ _ _ hb hx2, mem_writeU64_outside _ _ _ _ ha hx1]
    · rfl

theorem sysInvokeSignedC_mintTo {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    {K : UInt64 × UInt64 × UInt64 × UInt64} {inv : CpiInvocation} {mint dst auth : CpiAccountInfo}
    {rest : List CpiAccountInfo}
    (hT : MintToSpec s.cpiHandler K)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hinv : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)
    (hprog : key s inv.progKeyPtr = K) (hlen : 9 ≤ inv.dataLen) (hop : s.mem inv.dataPtr = 7)
    (hinfos : inv.infos = mint :: dst :: auth :: rest)
    (hap : Apart (mint.dataPtr + 36) (dst.dataPtr + 64))
    (hmax : mint.dataLen ≤ 10485760 ∧ dst.dataLen ≤ 10485760) :
    bytesAt s.mem dst.dataPtr 32 = bytesAt s.mem mint.keyPtr 32 ∧
    bytesAt s.mem mint.dataPtr 4 = ⟨#[1, 0, 0, 0]⟩ ∧
    bytesAt s.mem (mint.dataPtr + 4) 32 = bytesAt s.mem auth.keyPtr 32 ∧
    (s'.readU64 (mint.dataPtr + 36)).toNat = (s.readU64 (mint.dataPtr + 36)).toNat + (s.readU64 (inv.dataPtr + 1)).toNat ∧
    (s'.readU64 (dst.dataPtr + 64)).toNat = (s.readU64 (dst.dataPtr + 64)).toNat + (s.readU64 (inv.dataPtr + 1)).toNat ∧
    (∀ x, Outside x (mint.dataPtr + 36) → Outside x (dst.dataPtr + 64) → s'.mem x = s.mem x) := by
  obtain ⟨h0, -⟩ := sysInvoke_ran h
  subst hinv
  obtain ⟨c1, c2, c3, wm, wd, lm, ld, ov1, ov2, hm⟩ := hT s.mem _ mint dst auth rest hprog hlen hop hinfos h0
  have hin1 : mint ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen).infos := by
    rw [hinfos]; simp
  have hin2 : dst ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen).infos := by
    rw [hinfos]; simp
  obtain ⟨r1, r2, fr⟩ := sysInvoke_twoWords h hm
    (fun k hk => writable_field hin1 wm (by have := UInt64.le_iff_toNat_le.mp lm; simp at this ⊢; omega) hmax.1 hk)
    (fun k hk => writable_field hin2 wd (by have := UInt64.le_iff_toNat_le.mp ld; simp at this ⊢; omega) hmax.2 hk)
    hap
  have rr : ∀ p, rd s.mem p = s.readU64 p := fun _ => rfl
  simp only [rr] at ov1 ov2 r1 r2
  rw [r1, r2, add_toNat ov1, add_toNat ov2]
  exact ⟨c1, c2, c3, rfl, rfl, fr⟩

theorem sysInvokeSignedC_burn {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    {K : UInt64 × UInt64 × UInt64 × UInt64} {inv : CpiInvocation} {acct mint auth : CpiAccountInfo}
    {rest : List CpiAccountInfo}
    (hT : BurnSpec s.cpiHandler K)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hinv : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)
    (hprog : key s inv.progKeyPtr = K) (hlen : 9 ≤ inv.dataLen) (hop : s.mem inv.dataPtr = 8)
    (hinfos : inv.infos = acct :: mint :: auth :: rest)
    (hap : Apart (acct.dataPtr + 64) (mint.dataPtr + 36))
    (hmax : acct.dataLen ≤ 10485760 ∧ mint.dataLen ≤ 10485760) :
    bytesAt s.mem acct.dataPtr 32 = bytesAt s.mem mint.keyPtr 32 ∧
    bytesAt s.mem (acct.dataPtr + 32) 32 = bytesAt s.mem auth.keyPtr 32 ∧
    (s.readU64 (inv.dataPtr + 1)).toNat ≤ (s.readU64 (acct.dataPtr + 64)).toNat ∧
    (s.readU64 (inv.dataPtr + 1)).toNat ≤ (s.readU64 (mint.dataPtr + 36)).toNat ∧
    (s'.readU64 (acct.dataPtr + 64)).toNat = (s.readU64 (acct.dataPtr + 64)).toNat - (s.readU64 (inv.dataPtr + 1)).toNat ∧
    (s'.readU64 (mint.dataPtr + 36)).toNat = (s.readU64 (mint.dataPtr + 36)).toNat - (s.readU64 (inv.dataPtr + 1)).toNat ∧
    (∀ x, Outside x (acct.dataPtr + 64) → Outside x (mint.dataPtr + 36) → s'.mem x = s.mem x) := by
  obtain ⟨h0, -⟩ := sysInvoke_ran h
  subst hinv
  obtain ⟨c1, c2, wa, wm, la, lm, le1, le2, hm⟩ := hT s.mem _ acct mint auth rest hprog hlen hop hinfos h0
  have hin1 : acct ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen).infos := by
    rw [hinfos]; simp
  have hin2 : mint ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen).infos := by
    rw [hinfos]; simp
  obtain ⟨r1, r2, fr⟩ := sysInvoke_twoWords h hm
    (fun k hk => writable_field hin1 wa (by have := UInt64.le_iff_toNat_le.mp la; simp at this ⊢; omega) hmax.1 hk)
    (fun k hk => writable_field hin2 wm (by have := UInt64.le_iff_toNat_le.mp lm; simp at this ⊢; omega) hmax.2 hk)
    hap
  have rr : ∀ p, rd s.mem p = s.readU64 p := fun _ => rfl
  simp only [rr] at le1 le2 r1 r2
  rw [r1, r2, sub_toNat le1, sub_toNat le2]
  exact ⟨c1, c2, le1, le2, rfl, rfl, fr⟩

/-! ## From a call frame laid out as lean-svm's helpers lay it out -/

theorem invoke_mintTo {s t s1 : SvmState} {tp mint dest auth : AccountView} {b sp sig sl amt : UInt64}
    {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hT : MintToSpec s.cpiHandler K) (hh : t.cpiHandler = s.cpiHandler)
    (h : sysInvokeSignedC b (b + 88) 3 sig sl t = .ok 0 s1)
    (htp : AboveStack sp tp) (hmint : AboveStack sp mint) (hdst : AboveStack sp dest) (hauth : AboveStack sp auth)
    (frame : ∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → t.mem x = s.mem x)
    (f0 : t.readU64 b = tp + 8) (f1 : t.readU64 (b + 24) = b + 256) (f2 : t.readU64 (b + 32) = 9)
    (f3 : t.mem (b + 256) = 7) (f4 : t.readU64 (b + 257) = amt)
    (i0k : t.readU64 (b + 88) = mint + 8) (i0l : t.readU64 (b + 104) = s.readU64 (mint + 80))
    (i0d : t.readU64 (b + 112) = mint + 88)
    (i1l : t.readU64 (b + 160) = s.readU64 (dest + 80)) (i1d : t.readU64 (b + 168) = dest + 88)
    (i2k : t.readU64 (b + 200) = auth + 8)
    (hprog : key s (tp + 8) = K) (hap : Apart (mint + 124) (dest + 152))
    (hmax : s.readU64 (mint + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760) :
    bytesAt s.mem (dest + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
    bytesAt s.mem (mint + 88) 4 = ⟨#[1, 0, 0, 0]⟩ ∧
    bytesAt s.mem (mint + 92) 32 = bytesAt s.mem (auth + 8) 32 ∧
    (s1.readU64 (mint + 124)).toNat = (s.readU64 (mint + 124)).toNat + amt.toNat ∧
    (s1.readU64 (dest + 152)).toNat = (s.readU64 (dest + 152)).toNat + amt.toNat ∧
    (∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → Outside x (mint + 124) → Outside x (dest + 152) →
      s1.mem x = s.mem x) := by
  have e (a : UInt64) (c d : UInt64) : a + c + d = a + (c + d) := UInt64.add_assoc _ _ _
  have r : ∀ p, memReadU64 t.mem p = t.readU64 p := fun _ => rfl
  have hinfos : (decodeCpiInvocation t.mem b (b + 88) 3 sig sl).infos = decodeCpiInfos t.mem (b + 88) 3 := rfl
  simp only [decodeCpiInfos, r, e, UInt64.reduceAdd] at hinfos
  rw [i0k, i0l, i0d, i1l, i1d, i2k] at hinfos
  obtain ⟨c1, c2, c3, b1, b2, fr⟩ := sysInvokeSignedC_mintTo (hh ▸ hT) h rfl
    (by
      show key t (memReadU64 t.mem b) = _
      rw [r, f0, ← hprog]; unfold key
      simp only [e, UInt64.reduceAdd]
      rw [frame_word frame (by have := htp.add 8 (by decide); omega),
        frame_word frame (by have := htp.add 16 (by decide); omega),
        frame_word frame (by have := htp.add 24 (by decide); omega),
        frame_word frame (by have := htp.add 32 (by decide); omega)])
    (by show 9 ≤ memReadU64 t.mem (b + 32); rw [r, f2]; decide)
    (by show t.mem (memReadU64 t.mem (b + 24)) = 7; rw [r, f1, f3])
    hinfos
    (by simp only [e, UInt64.reduceAdd]; exact hap)
    (by simpa using hmax)
  have hd : (decodeCpiInvocation t.mem b (b + 88) 3 sig sl).dataPtr = b + 256 := by
    show memReadU64 t.mem (b + 24) = _; rw [r, f1]
  simp only [hd, e, UInt64.reduceAdd] at c1 c2 c3 b1 b2 fr
  rw [f4] at b1 b2
  have fb : ∀ (a : UInt64) (n : Nat), n ≤ 32 → sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 →
      bytesAt t.mem a n = bytesAt s.mem a n := fun a n hn ha => frame_bytes frame (by omega)
  have fw : ∀ a : UInt64, sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → t.readU64 a = s.readU64 a :=
    fun a ha => frame_word frame (by omega)
  rw [fb _ 32 (Nat.le_refl _) (hdst.add 88 (by decide)), fb _ 32 (Nat.le_refl _) (hmint.add 8 (by decide))] at c1
  rw [fb _ 4 (by decide) (hmint.add 88 (by decide))] at c2
  rw [fb _ 32 (Nat.le_refl _) (hmint.add 92 (by decide)), fb _ 32 (Nat.le_refl _) (hauth.add 8 (by decide))] at c3
  rw [fw _ (hmint.add 124 (by decide))] at b1
  rw [fw _ (hdst.add 152 (by decide))] at b2
  exact ⟨c1, c2, c3, b1, b2, fun x hx h1 h2 => (fr x h1 h2).trans (frame x hx)⟩

theorem invoke_burn {s t s1 : SvmState} {tp acct mint auth : AccountView} {b sp sig sl amt : UInt64}
    {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hT : BurnSpec s.cpiHandler K) (hh : t.cpiHandler = s.cpiHandler)
    (h : sysInvokeSignedC b (b + 88) 3 sig sl t = .ok 0 s1)
    (htp : AboveStack sp tp) (hacct : AboveStack sp acct) (hmint : AboveStack sp mint) (hauth : AboveStack sp auth)
    (frame : ∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → t.mem x = s.mem x)
    (f0 : t.readU64 b = tp + 8) (f1 : t.readU64 (b + 24) = b + 256) (f2 : t.readU64 (b + 32) = 9)
    (f3 : t.mem (b + 256) = 8) (f4 : t.readU64 (b + 257) = amt)
    (i0l : t.readU64 (b + 104) = s.readU64 (acct + 80)) (i0d : t.readU64 (b + 112) = acct + 88)
    (i1k : t.readU64 (b + 144) = mint + 8) (i1l : t.readU64 (b + 160) = s.readU64 (mint + 80))
    (i1d : t.readU64 (b + 168) = mint + 88)
    (i2k : t.readU64 (b + 200) = auth + 8)
    (hprog : key s (tp + 8) = K) (hap : Apart (acct + 152) (mint + 124))
    (hmax : s.readU64 (acct + 80) ≤ 10485760 ∧ s.readU64 (mint + 80) ≤ 10485760) :
    bytesAt s.mem (acct + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
    bytesAt s.mem (acct + 120) 32 = bytesAt s.mem (auth + 8) 32 ∧
    amt.toNat ≤ (s.readU64 (acct + 152)).toNat ∧ amt.toNat ≤ (s.readU64 (mint + 124)).toNat ∧
    (s1.readU64 (acct + 152)).toNat = (s.readU64 (acct + 152)).toNat - amt.toNat ∧
    (s1.readU64 (mint + 124)).toNat = (s.readU64 (mint + 124)).toNat - amt.toNat ∧
    (∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → Outside x (acct + 152) → Outside x (mint + 124) →
      s1.mem x = s.mem x) := by
  have e (a : UInt64) (c d : UInt64) : a + c + d = a + (c + d) := UInt64.add_assoc _ _ _
  have r : ∀ p, memReadU64 t.mem p = t.readU64 p := fun _ => rfl
  have hinfos : (decodeCpiInvocation t.mem b (b + 88) 3 sig sl).infos = decodeCpiInfos t.mem (b + 88) 3 := rfl
  simp only [decodeCpiInfos, r, e, UInt64.reduceAdd] at hinfos
  rw [i0l, i0d, i1k, i1l, i1d, i2k] at hinfos
  obtain ⟨c1, c2, l1, l2, b1, b2, fr⟩ := sysInvokeSignedC_burn (hh ▸ hT) h rfl
    (by
      show key t (memReadU64 t.mem b) = _
      rw [r, f0, ← hprog]; unfold key
      simp only [e, UInt64.reduceAdd]
      rw [frame_word frame (by have := htp.add 8 (by decide); omega),
        frame_word frame (by have := htp.add 16 (by decide); omega),
        frame_word frame (by have := htp.add 24 (by decide); omega),
        frame_word frame (by have := htp.add 32 (by decide); omega)])
    (by show 9 ≤ memReadU64 t.mem (b + 32); rw [r, f2]; decide)
    (by show t.mem (memReadU64 t.mem (b + 24)) = 8; rw [r, f1, f3])
    hinfos
    (by simp only [e, UInt64.reduceAdd]; exact hap)
    (by simpa using hmax)
  have hd : (decodeCpiInvocation t.mem b (b + 88) 3 sig sl).dataPtr = b + 256 := by
    show memReadU64 t.mem (b + 24) = _; rw [r, f1]
  simp only [hd, e, UInt64.reduceAdd] at c1 c2 l1 l2 b1 b2 fr
  rw [f4] at l1 l2 b1 b2
  have fb : ∀ a : UInt64, sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 →
      bytesAt t.mem a 32 = bytesAt s.mem a 32 := fun a ha => frame_bytes frame (by omega)
  have fw : ∀ a : UInt64, sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → t.readU64 a = s.readU64 a :=
    fun a ha => frame_word frame (by omega)
  rw [fb _ (hacct.add 88 (by decide)), fb _ (hmint.add 8 (by decide))] at c1
  rw [fb _ (hacct.add 120 (by decide)), fb _ (hauth.add 8 (by decide))] at c2
  rw [fw _ (hacct.add 152 (by decide))] at l1 b1
  rw [fw _ (hmint.add 124 (by decide))] at l2 b2
  exact ⟨c1, c2, l1, l2, b1, b2, fun x hx h1 h2 => (fr x h1 h2).trans (frame x hx)⟩

/-! ## The helpers' frames -/

/-- lean-svm's private `cpiExecMintTo`, copied (`tokenMintToSigned_eq` shows the copy is the same). -/
def cpiExecMT (tokProg : AccountView) (accs3Ptr : Ptr) (amount : UInt64) (signersPtr : Ptr) : SolanaM Unit := do
  let mint         ← loadU64 accs3Ptr 0
  let dest         ← loadU64 accs3Ptr 8
  let pdaAuthority ← loadU64 accs3Ptr 16
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8  data 0 7
  storeU64 data 1 amount
  writeMeta metas        mint         1 0
  writeMeta (metas + 16) dest         1 0
  writeMeta (metas + 32) pdaAuthority 0 1
  writeAccountInfo infos         mint
  writeAccountInfo (infos + 56)  dest
  writeAccountInfo (infos + 112) pdaAuthority
  writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 9
  let rc ← sysInvokeSignedC buf infos 3 signersPtr 1
  SolanaM.require (rc == 0) rc

set_option maxHeartbeats 2000000 in
theorem cpiExecMT_ok {tp mint dest auth : AccountView} {accs amt sig : UInt64} {s s' : SvmState} {u : Unit}
    (hsp : 272 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint) (hdst : AboveStack s.stackSp dest)
    (hauth : AboveStack s.stackSp auth)
    (a0 : s.readU64 (accs + 0) = mint) (a1 : s.readU64 (accs + 8) = dest) (a2 : s.readU64 (accs + 16) = auth)
    (h : cpiExecMT tp accs amt sig s = .ok u s') :
    ∃ t : SvmState, t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp - 272 ∧
      (∀ x : UInt64, x.toNat < (s.stackSp - 272).toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      t.readU64 (s.stackSp - 272 + 0) = tp + 8 ∧ t.readU64 (s.stackSp - 272 + 8) = s.stackSp - 272 + 40 ∧
      t.readU64 (s.stackSp - 272 + 16) = 3 ∧ t.readU64 (s.stackSp - 272 + 24) = s.stackSp - 272 + 256 ∧
      t.readU64 (s.stackSp - 272 + 32) = 9 ∧ t.mem (s.stackSp - 272 + 256) = 7 ∧
      t.readU64 (s.stackSp - 272 + 257) = amt ∧
      t.readU64 (s.stackSp - 272 + 88) = mint + 8 ∧ t.readU64 (s.stackSp - 272 + 104) = s.readU64 (mint + 80) ∧
      t.readU64 (s.stackSp - 272 + 112) = mint + 88 ∧ t.readU64 (s.stackSp - 272 + 160) = s.readU64 (dest + 80) ∧
      t.readU64 (s.stackSp - 272 + 168) = dest + 88 ∧ t.readU64 (s.stackSp - 272 + 200) = auth + 8 ∧
      t.readU64 (s.stackSp - 272 + 72) = auth + 8 ∧ t.mem (s.stackSp - 272 + 81) = 1 ∧
      sysInvokeSignedC (s.stackSp - 272) (s.stackSp - 272 + 88) 3 sig 1 t = .ok 0 s' := by
  have hbN : (s.stackSp - 272).toNat + 272 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 272).toNat + 272 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 272).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 272).toNat ∨ (s.stackSp - 272).toNat + 272 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  obtain ⟨hm80, hm80'⟩ := fact _ hmint 80 (by decide)
  have xm1 := hx _ hmint 1 (by decide); have xm2 := hx _ hmint 2 (by decide); have xm3 := hx _ hmint 3 (by decide)
  obtain ⟨hd80, hd80'⟩ := fact _ hdst 80 (by decide)
  have xd1 := hx _ hdst 1 (by decide); have xd2 := hx _ hdst 2 (by decide); have xd3 := hx _ hdst 3 (by decide)
  obtain ⟨ha80, ha80'⟩ := fact _ hauth 80 (by decide)
  have xa1 := hx _ hauth 1 (by decide); have xa2 := hx _ hauth 2 (by decide); have xa3 := hx _ hauth 3 (by decide)
  clear fact hx
  unfold cpiExecMT writeMeta writeAccountInfo writeInstruction storeU64 storeU8 loadU64 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a0] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a1] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a2] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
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
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, heq⟩
  · simp only [cpiHandler_writeU64, cpiHandler_writeU8]
  · simp only [stackSp_writeU64, stackSp_writeU8]
  · intro x hx
    rw [hbN.symm] at hx
    simp (disch := frame_disch) only [m_w64_out, m_w8_out]
  all_goals simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off,
    m_w8_off, mem_writeU8_self]

set_option maxHeartbeats 2000000 in
theorem tokenBurn_frame {tp acct mint auth : AccountView} {amt : UInt64} {s s' : SvmState} {u : Unit}
    (hsp : 272 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hacct : AboveStack s.stackSp acct) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth)
    (h : tokenBurn tp acct mint auth amt s = .ok u s') :
    ∃ t : SvmState, t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp - 272 ∧
      (∀ x : UInt64, x.toNat < (s.stackSp - 272).toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      t.readU64 (s.stackSp - 272 + 0) = tp + 8 ∧
      t.readU64 (s.stackSp - 272 + 24) = s.stackSp - 272 + 256 ∧
      t.readU64 (s.stackSp - 272 + 32) = 9 ∧ t.mem (s.stackSp - 272 + 256) = 8 ∧
      t.readU64 (s.stackSp - 272 + 257) = amt ∧
      t.readU64 (s.stackSp - 272 + 104) = s.readU64 (acct + 80) ∧ t.readU64 (s.stackSp - 272 + 112) = acct + 88 ∧
      t.readU64 (s.stackSp - 272 + 144) = mint + 8 ∧ t.readU64 (s.stackSp - 272 + 160) = s.readU64 (mint + 80) ∧
      t.readU64 (s.stackSp - 272 + 168) = mint + 88 ∧ t.readU64 (s.stackSp - 272 + 200) = auth + 8 ∧
      sysInvokeSignedC (s.stackSp - 272) (s.stackSp - 272 + 88) 3 0 0 t = .ok 0 s' := by
  have hbN : (s.stackSp - 272).toNat + 272 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 272).toNat + 272 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 272).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 272).toNat ∨ (s.stackSp - 272).toNat + 272 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  obtain ⟨hc80, hc80'⟩ := fact _ hacct 80 (by decide)
  have xc1 := hx _ hacct 1 (by decide); have xc2 := hx _ hacct 2 (by decide); have xc3 := hx _ hacct 3 (by decide)
  obtain ⟨hm80, hm80'⟩ := fact _ hmint 80 (by decide)
  have xm1 := hx _ hmint 1 (by decide); have xm2 := hx _ hmint 2 (by decide); have xm3 := hx _ hmint 3 (by decide)
  obtain ⟨ha80, ha80'⟩ := fact _ hauth 80 (by decide)
  have xa1 := hx _ hauth 1 (by decide); have xa2 := hx _ hauth 2 (by decide); have xa3 := hx _ hauth 3 (by decide)
  clear fact hx
  unfold tokenBurn writeMeta writeAccountInfo writeInstruction storeU64 storeU8 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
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
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, heq⟩
  · simp only [cpiHandler_writeU64, cpiHandler_writeU8]
  · simp only [stackSp_writeU64, stackSp_writeU8]
  · intro x hx
    rw [hbN.symm] at hx
    simp (disch := frame_disch) only [m_w64_out, m_w8_out]
  all_goals simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off,
    m_w8_off, mem_writeU8_self]

/-! ## What the calls do, seen from before them -/

/-- What a successful `MintTo` did: the destination is an account of the mint, the mint's authority is set and is
`auth`; the supply and the destination's balance rose by exactly `amt`; nothing else changed outside the stack
between `lo` and `hi`. -/
def MintMoved (s s' : SvmState) (lo hi : UInt64) (mint dest auth : AccountView) (amt : UInt64) : Prop :=
  bytesAt s.mem (dest + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
  bytesAt s.mem (mint + 88) 4 = ⟨#[1, 0, 0, 0]⟩ ∧
  bytesAt s.mem (mint + 92) 32 = bytesAt s.mem (auth + 8) 32 ∧
  (s'.readU64 (mint + 124)).toNat = (s.readU64 (mint + 124)).toNat + amt.toNat ∧
  (s'.readU64 (dest + 152)).toNat = (s.readU64 (dest + 152)).toNat + amt.toNat ∧
  (∀ x : UInt64, x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat → Outside x (mint + 124) → Outside x (dest + 152) →
    s'.mem x = s.mem x)

/-- What a successful `Burn` did: the account is of the mint and owned by `auth`; its balance and the supply
fell by exactly `amt` (which both held); nothing else changed outside the stack between `lo` and `hi`. -/
def BurnMoved (s s' : SvmState) (lo hi : UInt64) (acct mint auth : AccountView) (amt : UInt64) : Prop :=
  bytesAt s.mem (acct + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
  bytesAt s.mem (acct + 120) 32 = bytesAt s.mem (auth + 8) 32 ∧
  amt.toNat ≤ (s.readU64 (acct + 152)).toNat ∧ amt.toNat ≤ (s.readU64 (mint + 124)).toNat ∧
  (s'.readU64 (acct + 152)).toNat = (s.readU64 (acct + 152)).toNat - amt.toNat ∧
  (s'.readU64 (mint + 124)).toNat = (s.readU64 (mint + 124)).toNat - amt.toNat ∧
  (∀ x : UInt64, x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat → Outside x (acct + 152) → Outside x (mint + 124) →
    s'.mem x = s.mem x)

/-- lean-svm's `tokenBurn`, signed by a transaction signer, under the token program's spec. -/
theorem tokenBurn_ok {tp acct mint auth : AccountView} {amt : UInt64} {s s' : SvmState} {u : Unit}
    {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 272 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hacct : AboveStack s.stackSp acct) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth)
    (hT : BurnSpec s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (hap : Apart (acct + 152) (mint + 124))
    (hmax : s.readU64 (acct + 80) ≤ 10485760 ∧ s.readU64 (mint + 80) ≤ 10485760)
    (h : tokenBurn tp acct mint auth amt s = .ok u s') :
    BurnMoved s s' (s.stackSp - 272) s.stackSp acct mint auth amt ∧
      s'.stackSp = s.stackSp - 272 ∧ s'.cpiHandler = s.cpiHandler := by
  obtain ⟨t, hh, hts, fr, f0, f1, f2, f3, f4, i0l, i0d, i1k, i1l, i1d, i2k, heq⟩ :=
    tokenBurn_frame hsp htp hacct hmint hauth h
  rw [UInt64.add_zero] at f0
  obtain ⟨e1, e2⟩ := sysInvokeSignedC_fields heq
  exact ⟨invoke_burn hT hh heq htp hacct hmint hauth fr f0 f1 f2 f3 f4 i0l i0d i1k i1l i1d i2k hprog hap hmax,
    e1.trans hts, e2.trans hh⟩

theorem MintMoved.widen {s S s' : SvmState} {lo2 lo hi : UInt64} {mint dest auth : AccountView} {amt : UInt64}
    (hm : MintMoved S s' lo2 lo mint dest auth amt)
    (frS : ∀ x : UInt64, x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat → S.mem x = s.mem x)
    (hlo : lo2.toNat ≤ lo.toNat) (hhi : lo.toNat ≤ hi.toNat)
    (hmint : AboveStack hi mint) (hdst : AboveStack hi dest) (hauth : AboveStack hi auth) :
    MintMoved s s' lo2 hi mint dest auth amt := by
  obtain ⟨c1, c2, c3, b1, b2, fr⟩ := hm
  have fb : ∀ (a : UInt64) (n : Nat), n ≤ 32 → hi.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 →
      bytesAt S.mem a n = bytesAt s.mem a n := fun a n hn ha => frame_bytes frS (by omega)
  have fw : ∀ a : UInt64, hi.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → S.readU64 a = s.readU64 a :=
    fun a ha => frame_word frS (by omega)
  rw [fb _ 32 (Nat.le_refl _) (hdst.add 88 (by decide)), fb _ 32 (Nat.le_refl _) (hmint.add 8 (by decide))] at c1
  rw [fb _ 4 (by decide) (hmint.add 88 (by decide))] at c2
  rw [fb _ 32 (Nat.le_refl _) (hmint.add 92 (by decide)), fb _ 32 (Nat.le_refl _) (hauth.add 8 (by decide))] at c3
  rw [fw _ (hmint.add 124 (by decide))] at b1
  rw [fw _ (hdst.add 152 (by decide))] at b2
  refine ⟨c1, c2, c3, b1, b2, fun x hx h1 h2 => ?_⟩
  rcases Nat.lt_or_ge x.toNat lo.toNat with hl | hl
  · have hx' : x.toNat < lo2.toNat := by rcases hx with hx | hx <;> omega
    exact (fr x (Or.inl hx') h1 h2).trans (frS x (Or.inl hl))
  · rcases hx with hx | hx
    · exact absurd (Nat.lt_of_lt_of_le hx hlo) (Nat.not_lt.mpr hl)
    · exact (fr x (Or.inr (by omega)) h1 h2).trans (frS x (Or.inr hx))

/-- lean-svm's `tokenMintToSigned`, with its private helper replaced by the copy. -/
theorem tokenMintToSigned_eq (tp mint dest pda : AccountView) (amt : UInt64) (tag : UInt32) (keySeed : Ptr)
    (bump : UInt8) :
    tokenMintToSigned tp mint dest pda amt tag keySeed bump = (do
      let sbuf ← stackAlloc 96
      storeU64 sbuf 0  mint
      storeU64 sbuf 8  dest
      storeU64 sbuf 16 pda
      let seedBuf    := sbuf + 24
      let seedsArr   := sbuf + 32
      let signersArr := sbuf + 80
      storeU32 seedBuf 0 tag
      storeU8  seedBuf 4 bump
      storeU64 seedsArr 0  seedBuf
      storeU64 seedsArr 8  4
      storeU64 seedsArr 16 keySeed
      storeU64 seedsArr 24 32
      storeU64 seedsArr 32 (seedBuf + 4)
      storeU64 seedsArr 40 1
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 3
      cpiExecMT tp sbuf amt signersArr) := by
  unfold tokenMintToSigned cpiExecMT
  delta_private
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- lean-svm's `tokenMintToSigned` (the program signs for the mint authority `pda` with seeds
`[tag, key at keySeed, bump]`), under the token program's spec: what `MintMoved` says, with the call's 368 bytes
of stack the only other bytes written. Under Agave's signer rule: unless the caller holds `pda`'s signature, the
call succeeded only because `pda` is the address those seeds derive with the caller's program id. -/
theorem tokenMintToSigned_ok {tp mint dest pda : AccountView} {amt : UInt64} {tag : UInt32} {keySeed : Ptr}
    {bump : UInt8} {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 368 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint) (hdst : AboveStack s.stackSp dest)
    (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp keySeed)
    (hT : MintToSpec s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (hap : Apart (mint + 124) (dest + 152))
    (hmax : s.readU64 (mint + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (h : tokenMintToSigned tp mint dest pda amt tag keySeed bump s = .ok u s') :
    MintMoved s s' (s.stackSp - 368) s.stackSp mint dest pda amt ∧
    (∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners s.cpiHandler cs progId →
      ¬ cs (bytesAt s.mem (pda + 8) 32) →
      createProgramAddress [tagBytes tag, bytesAt s.mem keySeed 32, ⟨#[bump]⟩] progId =
        some (bytesAt s.mem (pda + 8) 32)) ∧
    s'.stackSp = s.stackSp - 368 ∧ s'.cpiHandler = s.cpiHandler := by
  have h368 : (s.stackSp - 368).toNat + 368 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have e : s.stackSp - 96 - 272 = s.stackSp - 368 := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  rw [tokenMintToSigned_eq] at h
  unfold stackAlloc storeU64 storeU32 storeU8 at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hbN : (s.stackSp - 96).toNat + 96 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 96).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  rw [← e] at h368 ⊢
  generalize s.stackSp - 96 = b at h hbN hbR h368 ⊢
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    simp only [rawStoreU64, rawStoreU32, rawStoreU8, SvmStep.ok.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
  have hsp' : b.toNat ≤ s.stackSp.toNat := by omega
  obtain ⟨S1, hS1, h⟩ : ∃ S1 : SvmState, S1 = _ ∧ cpiExecMT tp b amt (b + 80) S1 = .ok u s' := ⟨_, rfl, h⟩
  have frS : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → S1.mem x = s.mem x := by
    intro x hx; rw [← hbN] at hx; rw [hS1]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
  have fw : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → S1.readU64 a = s.readU64 a :=
    fun a ha => frame_word frS (by omega)
  have fb : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 →
      bytesAt S1.mem a 32 = bytesAt s.mem a 32 := fun a ha => frame_bytes frS (by omega)
  have hsS : S1.stackSp = b := by rw [hS1]; simp
  have hhS : S1.cpiHandler = s.cpiHandler := by rw [hS1]; simp
  have hsp'' : S1.stackSp.toNat ≤ s.stackSp.toNat := hsS ▸ hsp'
  obtain ⟨t, hh, hts, frT, f0, f6, f7, f1, f2, f3, f4, i0k, i0l, i0d, i1l, i1d, i2k, m2k, m2s, heq⟩ :=
    cpiExecMT_ok (s := S1) (by rw [hS1]; simp; omega) (htp.mono hsp'') (hmint.mono hsp'') (hdst.mono hsp'')
      (hpda.mono hsp'')
      (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
      (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
      (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]) h
  rw [UInt64.add_zero] at f0
  have hm1 := invoke_mintTo (hhS ▸ hT) hh heq (htp.mono hsp'') (hmint.mono hsp'') (hdst.mono hsp'') (hpda.mono hsp'')
    frT f0 f1 f2 f3 f4 i0k i0l i0d i1l i1d i2k
    (by rw [← hprog]; unfold key; simp only [UInt64.add_assoc, UInt64.reduceAdd]
        rw [fw _ (htp.add 8 (by decide)), fw _ (htp.add 16 (by decide)), fw _ (htp.add 24 (by decide)),
          fw _ (htp.add 32 (by decide))])
    hap (by rw [fw _ (hmint.add 80 (by decide)), fw _ (hdst.add 80 (by decide))]; exact hmax)
  obtain ⟨e1, e2⟩ := sysInvokeSignedC_fields heq
  rw [hsS] at hm1 hts frT f6 f7 f1 f2 f3 f4 i0k i0l i0d i1l i1d i2k m2k m2s heq
  refine ⟨MintMoved.widen hm1 frS (by omega) hsp' hmint hdst hpda, fun cs progId hA hns => ?_,
    e1.trans hts, e2.trans (hh.trans hhS)⟩
  -- the authority asked a signature of, and the seeds the call passed
  have hkey : bytesAt t.mem (pda + 8) 32 = bytesAt s.mem (pda + 8) 32 := by
    rw [frame_bytes frT (by have := hpda.add 8 (by decide); omega)]; exact fb _ (hpda.add 8 (by decide))
  rw [← hkey] at hns ⊢
  obtain ⟨g, hg, hd⟩ := sysInvokeSignedC_signer_derived (s := t) (hh.trans hhS ▸ hA) heq (by
    have r : ∀ p, memReadU64 t.mem p = t.readU64 p := fun _ => rfl
    show _ ∈ List.map _ (List.filter _ (decodeMetas t.mem (memReadU64 t.mem (b - 272 + 8))
      (memReadU64 t.mem (b - 272 + 16)).toNat))
    rw [r, r, f6, f7]
    let m2 : Meta := ⟨t.readU64 (b - 272 + 40 + 16 + 16), t.mem (b - 272 + 40 + 16 + 16 + 8) != 0,
      t.mem (b - 272 + 40 + 16 + 16 + 9) != 0⟩
    have hm : m2 ∈ decodeMetas t.mem (b - 272 + 40) (3 : UInt64).toNat := by
      show m2 ∈ decodeMetas t.mem _ 3
      simp only [decodeMetas, List.mem_cons]; right; right; left; rfl
    have hs : m2.isSigner = true := by
      show (t.mem (b - 272 + 40 + 16 + 16 + 9) != 0) = true
      simp only [UInt64.add_assoc, UInt64.reduceAdd]; rw [m2s]; decide
    have hk : bytesAt t.mem m2.keyPtr 32 = bytesAt t.mem (pda + 8) 32 := by
      show bytesAt t.mem (t.readU64 (b - 272 + 40 + 16 + 16)) 32 = _
      simp only [UInt64.add_assoc, UInt64.reduceAdd]; rw [m2k]
    exact List.mem_map.mpr ⟨m2, List.mem_filter.mpr ⟨hm, hs⟩, hk⟩) hns
  have frTS : ∀ a : UInt64, b.toNat ≤ a.toNat → t.mem a = S1.mem a := fun a ha => frT a (Or.inr ha)
  have peel : ∀ c : UInt64, c.toNat < 4000 → t.readU64 (b + c) = S1.readU64 (b + c) := fun c hc =>
    readU64_congr fun k hk => frTS _ (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [UInt64.toNat_add, UInt64.toNat_add]; omega)
  simp only [UInt64.reduceToNat] at hg
  simp only [decodeSeeds, decodeSeedGroup.readU64m, List.mem_singleton, readU64_mk, UInt64.add_assoc,
    UInt64.reduceAdd] at hg
  rw [peel 80 (by decide), peel 88 (by decide)] at hg
  have r80 : S1.readU64 (b + 80) = b + 32 := by
    rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r88 : S1.readU64 (b + 88) = 3 := by
    rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [r80, r88] at hg
  simp only [UInt64.reduceToNat, decodeSeedGroup, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc,
    UInt64.reduceAdd] at hg
  rw [peel 32 (by decide), peel 40 (by decide), peel 48 (by decide), peel 56 (by decide), peel 64 (by decide),
    peel 72 (by decide)] at hg
  have rs : S1.readU64 (b + 32) = b + 24 ∧ S1.readU64 (b + 40) = 4 ∧ S1.readU64 (b + 48) = keySeed ∧
      S1.readU64 (b + 56) = 32 ∧ S1.readU64 (b + 64) = b + 28 ∧ S1.readU64 (b + 72) = 1 := by
    rw [hS1]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [rs.1, rs.2.1, rs.2.2.1, rs.2.2.2.1, rs.2.2.2.2.1, rs.2.2.2.2.2] at hg
  simp only [UInt64.reduceToNat] at hg
  rw [show min 4 33 = 4 from rfl, show min 32 33 = 32 from rfl, show min 1 33 = 1 from rfl] at hg
  subst hg
  have hk1 : bytesAt t.mem keySeed 32 = bytesAt s.mem keySeed 32 := by
    rw [frame_bytes frT (by have := hks.add 0 (by decide); rw [UInt64.add_zero] at this; omega)]
    exact fb _ (by have := hks.add 0 (by decide); rw [UInt64.add_zero] at this; exact this)
  have hk0 : bytesAt t.mem (b + 24) 4 = tagBytes tag := by
    rw [bytesAt_four]; simp only [UInt64.add_assoc, UInt64.reduceAdd]
    have m : ∀ c : UInt64, c.toNat < 4000 → t.mem (b + c) = S1.mem (b + c) := fun c hc =>
      frTS _ (by rw [UInt64.toNat_add]; omega)
    rw [m 24 (by decide), m 25 (by decide), m 26 (by decide), m 27 (by decide), hS1]
    simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3]
    rfl
  have hk2 : bytesAt t.mem (b + 28) 1 = ⟨#[bump]⟩ := by
    rw [bytesAt_one, frTS _ (by rw [UInt64.toNat_add]; simp; omega), hS1]
    simp (disch := frame_disch) only [m_w64_off, mem_writeU8_self]
  rw [hk0, hk1, hk2] at hd
  exact hd

end Kit
