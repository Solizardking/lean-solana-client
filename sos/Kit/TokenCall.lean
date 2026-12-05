import Kit.Token

/-!
# Token transfers through lean-svm's call helpers, proven

`tokenTransferChecked_ok` and `tokenTransferCheckedSigned_ok` follow lean-svm's `TransferChecked` helpers byte by
byte: the frame they build on the stack (the instruction, its four account metas and infos, its data, and for
the signed one the seeds), then the invocation. Under `TransferCheckedSpec` the result is `TokenMoved`: the
token program's checks held, exactly `amount` moved from the source's balance to the destination's, their
total is unchanged, and no other byte changed but the helper's stack. Under `AgaveSigners`, a signed call whose
authority the caller does not hold as signer succeeded only because the seeds derive the authority.
`transferTokens` and `transferTokensSigned` add the check that the program called is SPL Token, so the
program's id need not be assumed.

What is assumed, besides the two specs: the accounts lie above the stack pointer with 16 MiB to spare before the
end of memory (`AboveStack`; the loader puts them in the input region, above the stack), the stack has the
376 or 448 bytes the helper uses, the two balances are apart, and the two accounts' data are within Solana's
10 MiB. lean-svm's private helper is copied (`cpiExecTC`) and shown equal to it.
-/

namespace Kit

open LeanSVM LeanSVM.CPI

/-- lean-svm's private `cpiExecTransferChecked`, copied (`tokenTransferChecked_eq` shows the copy is the same). -/
def cpiExecTC (tokProg : AccountView) (accs4Ptr : Ptr) (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) :
    SolanaM Unit := do
  let source    ← loadU64 accs4Ptr 0
  let mint      ← loadU64 accs4Ptr 8
  let dest      ← loadU64 accs4Ptr 16
  let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas        source    1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) dest      1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

theorem tokenTransferChecked_eq (tp src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) :
    tokenTransferChecked tp src mint dst auth amt dec = (do
      let accs4 ← stackAlloc 32
      storeU64 accs4 0 src
      storeU64 accs4 8 mint
      storeU64 accs4 16 dst
      storeU64 accs4 24 auth
      cpiExecTC tp accs4 amt dec 0) := by
  unfold tokenTransferChecked cpiExecTC
  delta_private
  rfl

/-- Address arithmetic about the stack and the accounts, by `omega` on the goal alone (the context may hold
large states, so nothing is simplified there: the facts `omega` needs are stated on `toNat` beforehand). -/
macro "region_omega" : tactic => `(tactic| (simp only [ne_eq, ← UInt64.toNat_inj, UInt64.le_iff_toNat_le,
  UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow]; omega))

/-- An account lies above the stack pointer `sp`, with room for its fields and data (16 MiB) before the end of
memory: true of every account the loader serializes, which sits in the input region above the stack. -/
def AboveStack (sp a : UInt64) : Prop := sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 24 < 2 ^ 64

theorem bytesAt_congr {m m' : Mem} {a : UInt64} {n : Nat} (h : ∀ i < n, m' (a + i.toUInt64) = m (a + i.toUInt64)) :
    bytesAt m' a n = bytesAt m a n := by
  unfold bytesAt
  congr 2
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem frame_bytes {s t : SvmState} {b sp a : UInt64} {n : Nat}
    (frame : ∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → t.mem x = s.mem x)
    (ha : sp.toNat ≤ a.toNat ∧ a.toNat + n < 2 ^ 64) : bytesAt t.mem a n = bytesAt s.mem a n :=
  bytesAt_congr fun i hi => frame _ (by
    obtain ⟨h1, h2⟩ := ha
    right; rw [UInt64.toNat_add]; simp; omega)

/-- A field `c` bytes into an account above the stack is above the stack, with `2^23` bytes to spare. -/
theorem AboveStack.add {sp a : UInt64} (ha : AboveStack sp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 23) :
    sp.toNat ≤ (a + c).toNat ∧ (a + c).toNat + 2 ^ 23 < 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega

theorem frame_word {s t : SvmState} {b sp a : UInt64}
    (frame : ∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → t.mem x = s.mem x)
    (ha : sp.toNat ≤ a.toNat ∧ a.toNat + 8 < 2 ^ 64) : t.readU64 a = s.readU64 a :=
  readU64_congr fun k hk => frame _ (by
    have := UInt64.lt_iff_toNat_lt.mp hk
    right; rw [UInt64.toNat_add]; simp at this; omega)

/-- A `TransferChecked` call at stack frame `[b, sp)` laid out as lean-svm's helper lays it out, succeeding
under the spec: what it checked and did, in terms of the state `s` before the frame was written. -/
theorem invoke_transferChecked {s t s1 : SvmState} {tp source mint dest auth : AccountView} {b sp sig sl amt : UInt64}
    {dec : UInt8} {tokenProgram : UInt64 × UInt64 × UInt64 × UInt64} {P : Mem → UInt64 → UInt64 → Prop}
    (hT : TransferCheckedSpecFor P s.cpiHandler tokenProgram) (hh : t.cpiHandler = s.cpiHandler)
    (h : sysInvokeSignedC b (b + 104) 4 sig sl t = .ok 0 s1)
    (htp : AboveStack sp tp) (hsrc : AboveStack sp source) (hmint : AboveStack sp mint)
    (hdst : AboveStack sp dest) (hauth : AboveStack sp auth)
    (frame : ∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → t.mem x = s.mem x)
    (f0 : t.readU64 b = tp + 8) (f1 : t.readU64 (b + 24) = b + 328) (f2 : t.readU64 (b + 32) = 10)
    (f3 : t.mem (b + 328) = 12) (f4 : t.readU64 (b + 329) = amt) (f5 : t.mem (b + 337) = dec)
    (i0 : t.readU64 (b + 128) = source + 88) (i0l : t.readU64 (b + 120) = s.readU64 (source + 80))
    (i1k : t.readU64 (b + 160) = mint + 8) (i1d : t.readU64 (b + 184) = mint + 88)
    (i1l : t.readU64 (b + 176) = s.readU64 (mint + 80))
    (i2 : t.readU64 (b + 240) = dest + 88) (i2l : t.readU64 (b + 232) = s.readU64 (dest + 80))
    (i3k : t.readU64 (b + 272) = auth + 8)
    (hprog : key s (tp + 8) = tokenProgram)
    (hap : Apart (source + 152) (dest + 152))
    (hmax : s.readU64 (source + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (hP : ∀ m : Mem, (∀ x : UInt64, sp.toNat ≤ x.toNat → m x = s.mem x) → P m (mint + 88) (s.readU64 (mint + 80))) :
    bytesAt s.mem (source + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
    bytesAt s.mem (dest + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
    bytesAt s.mem (source + 120) 32 = bytesAt s.mem (auth + 8) 32 ∧
    s.mem (mint + 132) = dec ∧
    (s1.readU64 (source + 152)).toNat = (s.readU64 (source + 152)).toNat - amt.toNat ∧
    amt.toNat ≤ (s.readU64 (source + 152)).toNat ∧
    (s1.readU64 (dest + 152)).toNat = (s.readU64 (dest + 152)).toNat + amt.toNat ∧
    (s1.readU64 (source + 152)).toNat + (s1.readU64 (dest + 152)).toNat =
      (s.readU64 (source + 152)).toNat + (s.readU64 (dest + 152)).toNat ∧
    (∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → Outside x (source + 152) → Outside x (dest + 152) →
      s1.mem x = s.mem x) := by
  have e (a : UInt64) (c d : UInt64) : a + c + d = a + (c + d) := UInt64.add_assoc _ _ _
  have r : ∀ p, memReadU64 t.mem p = t.readU64 p := fun _ => rfl
  have hinfos : (decodeCpiInvocation t.mem b (b + 104) 4 sig sl).infos =
      decodeCpiInfos t.mem (b + 104) 4 := rfl
  -- the four infos, as decoded
  simp only [decodeCpiInfos, r, e, UInt64.reduceAdd] at hinfos
  rw [i0, i0l, i1k, i1d, i1l, i2, i2l, i3k] at hinfos
  have hT' : TransferCheckedSpecFor P t.cpiHandler tokenProgram := hh ▸ hT
  obtain ⟨c1, c2, c3, c4, b1, b2, b3, b4, fr⟩ := sysInvokeSignedC_transferChecked hT' h rfl
    (by
      show key t (memReadU64 t.mem b) = _
      rw [r, f0, ← hprog]; unfold key
      simp only [e, UInt64.reduceAdd]
      rw [frame_word frame (by have := htp.add 8 (by decide); omega),
        frame_word frame (by have := htp.add 16 (by decide); omega),
        frame_word frame (by have := htp.add 24 (by decide); omega),
        frame_word frame (by have := htp.add 32 (by decide); omega)])
    (by show 10 ≤ memReadU64 t.mem (b + 32); rw [r, f2]; decide)
    (by show t.mem (memReadU64 t.mem (b + 24)) = 12; rw [r, f1, f3])
    hinfos
    (by simp only [e, UInt64.reduceAdd]; exact hap)
    (by simpa using hmax)
    (hP t.mem fun x hx => frame x (Or.inr hx))
  have hd : (decodeCpiInvocation t.mem b (b + 104) 4 sig sl).dataPtr = b + 328 := by
    show memReadU64 t.mem (b + 24) = _; rw [r, f1]
  simp only [hd, e, UInt64.reduceAdd] at c1 c2 c3 c4 b1 b2 b3 b4 fr
  rw [f4] at b1 b2 b3
  rw [f5] at c4
  have fb : ∀ a : UInt64, sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → bytesAt t.mem a 32 = bytesAt s.mem a 32 :=
    fun a ha => frame_bytes frame (by omega)
  have fw : ∀ a : UInt64, sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → t.readU64 a = s.readU64 a :=
    fun a ha => frame_word frame (by omega)
  rw [fb _ (hsrc.add 88 (by decide)), fb _ (hmint.add 8 (by decide))] at c1
  rw [fb _ (hdst.add 88 (by decide)), fb _ (hmint.add 8 (by decide))] at c2
  rw [fb _ (hsrc.add 120 (by decide)), fb _ (hauth.add 8 (by decide))] at c3
  rw [frame _ (Or.inr (hmint.add 132 (by decide)).1)] at c4
  rw [fw _ (hsrc.add 152 (by decide))] at b1 b2 b4
  rw [fw _ (hdst.add 152 (by decide))] at b3 b4
  exact ⟨c1, c2, c3, c4, b1, b2, b3, b4, fun x hx h1 h2 => (fr x h1 h2).trans (frame x hx)⟩

@[simp] theorem readU64_setStackSp (s : SvmState) (v p : UInt64) :
    ({ s with stackSp := v } : SvmState).readU64 p = s.readU64 p := rfl

/-! Reading back a stack frame at `b`: writes at `b + c`, reads at `b + d`, with `c` and `d` literals, so the
side conditions are decided by evaluation; reads of accounts above the frame need one fact each. -/

section frame
variable {s : SvmState} {b c d a x v : UInt64} {w : UInt8}

theorem rd_w64_off (hb : b.toNat + 4096 < 2 ^ 64) (hc : c.toNat < 4000) (hd : d.toNat < 4000)
    (h : c.toNat + 8 ≤ d.toNat ∨ d.toNat + 8 ≤ c.toNat) : (s.writeU64 (b + c) v).readU64 (b + d) = s.readU64 (b + d) :=
  readU64_writeU64_disjoint _ _ _ _ (by region_omega) (by region_omega) (by region_omega)
theorem rd_w8_off (hb : b.toNat + 4096 < 2 ^ 64) (hc : c.toNat < 4000) (hd : d.toNat < 4000)
    (h : c.toNat < d.toNat ∨ d.toNat + 8 ≤ c.toNat) : (s.writeU8 (b + c) w).readU64 (b + d) = s.readU64 (b + d) :=
  readU64_writeU8_outside _ _ _ _ (by region_omega) (by region_omega)
theorem m_w64_off (hb : b.toNat + 4096 < 2 ^ 64) (hc : c.toNat < 4000) (hd : d.toNat < 4000)
    (h : d.toNat < c.toNat ∨ c.toNat + 8 ≤ d.toNat) : (s.writeU64 (b + c) v).mem (b + d) = s.mem (b + d) :=
  mem_writeU64_outside _ _ _ _ (by region_omega) (by region_omega)
theorem m_w8_off (hc : c.toNat < 4000) (hd : d.toNat < 4000)
    (h : c.toNat ≠ d.toNat) : (s.writeU8 (b + c) w).mem (b + d) = s.mem (b + d) :=
  mem_writeU8_ne _ _ _ _ (by region_omega)
theorem rd_w32_off {w4 : UInt32} (hb : b.toNat + 4096 < 2 ^ 64) (hc : c.toNat < 4000) (hd : d.toNat < 4000)
    (h : c.toNat + 4 ≤ d.toNat ∨ d.toNat + 8 ≤ c.toNat) : (s.writeU32 (b + c) w4).readU64 (b + d) = s.readU64 (b + d) :=
  readU64_writeU32_outside _ _ _ _ (by region_omega) (by region_omega) (by region_omega)
theorem m_w32_off {w4 : UInt32} (hb : b.toNat + 4096 < 2 ^ 64) (hc : c.toNat < 4000) (hd : d.toNat < 4000)
    (h : d.toNat < c.toNat ∨ c.toNat + 4 ≤ d.toNat) : (s.writeU32 (b + c) w4).mem (b + d) = s.mem (b + d) :=
  mem_writeU32_outside _ _ _ _ (by region_omega) (by region_omega)
theorem rd_w32_above {n : Nat} {w4 : UInt32} (ha : b.toNat + n ≤ a.toNat) (hb : b.toNat + 4096 < 2 ^ 64)
    (hc : c.toNat + 4 ≤ n) (hn : n ≤ 4000) (ha' : a.toNat + 8 < 2 ^ 64) :
    (s.writeU32 (b + c) w4).readU64 a = s.readU64 a :=
  readU64_writeU32_outside _ _ _ _ (by region_omega) (by region_omega) (by region_omega)
theorem rd_w64_above {n : Nat} (ha : b.toNat + n ≤ a.toNat) (hb : b.toNat + 4096 < 2 ^ 64) (hc : c.toNat + 8 ≤ n) (hn : n ≤ 4000)
    (ha' : a.toNat + 8 < 2 ^ 64) : (s.writeU64 (b + c) v).readU64 a = s.readU64 a :=
  readU64_writeU64_disjoint _ _ _ _ (by region_omega) (by region_omega) (by region_omega)
theorem rd_w8_above {n : Nat} (ha : b.toNat + n ≤ a.toNat) (hb : b.toNat + 4096 < 2 ^ 64) (hc : c.toNat + 1 ≤ n) (hn : n ≤ 4000)
    (ha' : a.toNat + 8 < 2 ^ 64) : (s.writeU8 (b + c) w).readU64 a = s.readU64 a :=
  readU64_writeU8_outside _ _ _ _ (by region_omega) (by region_omega)
theorem m_w64_out {n : Nat} (hx : x.toNat < b.toNat ∨ b.toNat + n ≤ x.toNat) (hb : b.toNat + 4096 < 2 ^ 64)
    (hc : c.toNat + 8 ≤ n) (hn : n ≤ 4000) : (s.writeU64 (b + c) v).mem x = s.mem x :=
  mem_writeU64_outside _ _ _ _ (by region_omega) (by region_omega)
theorem m_w8_out {n : Nat} (hx : x.toNat < b.toNat ∨ b.toNat + n ≤ x.toNat) (hb : b.toNat + 4096 < 2 ^ 64)
    (hc : c.toNat + 1 ≤ n) (hn : n ≤ 4000) : (s.writeU8 (b + c) w).mem x = s.mem x :=
  mem_writeU8_ne _ _ _ _ (by region_omega)
theorem m_w32_out {n : Nat} (hx : x.toNat < b.toNat ∨ b.toNat + n ≤ x.toNat) (hb : b.toNat + 4096 < 2 ^ 64)
    (hc : c.toNat + 4 ≤ n) (hn : n ≤ 4000) {w : UInt32} : (s.writeU32 (b + c) w).mem x = s.mem x :=
  mem_writeU32_outside _ _ _ _ (by region_omega) (by region_omega)

end frame

/-- Side conditions of the frame lemmas: literal arithmetic, or a fact in context. -/
macro "frame_disch" : tactic => `(tactic| first | decide | assumption)

set_option maxHeartbeats 2000000 in
/-- What lean-svm's `TransferChecked` call writes before invoking: a frame of 344 bytes below the stack pointer,
holding the instruction, its metas and infos and data as `invoke_transferChecked` reads them; nothing else
changes. A successful call then invoked the token program on it with result 0. -/
theorem cpiExecTC_ok {tp source mint dest auth : AccountView} {accs amt sig : UInt64} {dec : UInt8}
    {s s' : SvmState} {u : Unit}
    (hsp : 344 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hauth : AboveStack s.stackSp auth)
    (a0 : s.readU64 (accs + 0) = source) (a1 : s.readU64 (accs + 8) = mint) (a2 : s.readU64 (accs + 16) = dest)
    (a3 : s.readU64 (accs + 24) = auth)
    (h : cpiExecTC tp accs amt dec sig s = .ok u s') :
    ∃ t : SvmState, t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp - 344 ∧
      (∀ x : UInt64, x.toNat < (s.stackSp - 344).toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      t.readU64 (s.stackSp - 344 + 0) = tp + 8 ∧ t.readU64 (s.stackSp - 344 + 8) = s.stackSp - 344 + 40 ∧
      t.readU64 (s.stackSp - 344 + 16) = 4 ∧ t.readU64 (s.stackSp - 344 + 24) = s.stackSp - 344 + 328 ∧
      t.readU64 (s.stackSp - 344 + 32) = 10 ∧ t.mem (s.stackSp - 344 + 328) = 12 ∧
      t.readU64 (s.stackSp - 344 + 329) = amt ∧ t.mem (s.stackSp - 344 + 337) = dec ∧
      t.readU64 (s.stackSp - 344 + 128) = source + 88 ∧
      t.readU64 (s.stackSp - 344 + 120) = s.readU64 (source + 80) ∧
      t.readU64 (s.stackSp - 344 + 160) = mint + 8 ∧ t.readU64 (s.stackSp - 344 + 184) = mint + 88 ∧
      t.readU64 (s.stackSp - 344 + 176) = s.readU64 (mint + 80) ∧
      t.readU64 (s.stackSp - 344 + 240) = dest + 88 ∧
      t.readU64 (s.stackSp - 344 + 232) = s.readU64 (dest + 80) ∧
      t.readU64 (s.stackSp - 344 + 272) = auth + 8 ∧
      t.readU64 (s.stackSp - 344 + 88) = auth + 8 ∧ t.mem (s.stackSp - 344 + 97) = 1 ∧
      sysInvokeSignedC (s.stackSp - 344) (s.stackSp - 344 + 104) 4 sig (if sig == 0 then 0 else 1) t = .ok 0 s' := by
  have hbN : (s.stackSp - 344).toNat + 344 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 344).toNat + 344 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 344).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  obtain ⟨hs80, hs80'⟩ := fact _ hsrc 80 (by decide)
  obtain ⟨hm80, hm80'⟩ := fact _ hmint 80 (by decide)
  obtain ⟨hd80, hd80'⟩ := fact _ hdst 80 (by decide)
  obtain ⟨ha80, ha80'⟩ := fact _ hauth 80 (by decide)
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 344).toNat ∨ (s.stackSp - 344).toNat + 344 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  have xs1 := hx _ hsrc 1 (by decide); have xs2 := hx _ hsrc 2 (by decide); have xs3 := hx _ hsrc 3 (by decide)
  have xm1 := hx _ hmint 1 (by decide); have xm2 := hx _ hmint 2 (by decide); have xm3 := hx _ hmint 3 (by decide)
  have xd1 := hx _ hdst 1 (by decide); have xd2 := hx _ hdst 2 (by decide); have xd3 := hx _ hdst 3 (by decide)
  have xa1 := hx _ hauth 1 (by decide); have xa2 := hx _ hauth 2 (by decide); have xa3 := hx _ hauth 3 (by decide)
  clear fact hx
  unfold cpiExecTC writeMeta writeAccountInfo writeInstruction storeU64 storeU8 loadU64 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  -- the four account pointers, from the caller's array
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a0] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a1] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a2] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a3] at hv; subst hv
  -- the frame
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  -- every store and load, one at a time, each load's value read back from `s`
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
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, heq⟩
  · simp only [cpiHandler_writeU64, cpiHandler_writeU8]
  · simp only [stackSp_writeU64, stackSp_writeU8]
  · intro x hx
    rw [hbN.symm] at hx
    simp (disch := frame_disch) only [m_w64_out, m_w8_out]
  all_goals simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off,
    m_w8_off, mem_writeU8_self]

/-! ## What a call leaves of the stack pointer and the handler -/

theorem sysInvokeSignedC_fields {ixPtr infosPtr infosLen seedsPtr seedsLen rc : UInt64} {s s' : SvmState}
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler := by
  unfold sysInvokeSignedC at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · dsimp only at h
    split at h <;> (simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩)

theorem cpiExecTC_fields {tp source mint dest auth : AccountView} {accs amt sig : UInt64} {dec : UInt8}
    {s s' : SvmState} {u : Unit}
    (hsp : 344 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hauth : AboveStack s.stackSp auth)
    (a0 : s.readU64 (accs + 0) = source) (a1 : s.readU64 (accs + 8) = mint) (a2 : s.readU64 (accs + 16) = dest)
    (a3 : s.readU64 (accs + 24) = auth)
    (h : cpiExecTC tp accs amt dec sig s = .ok u s') :
    s'.stackSp = s.stackSp - 344 ∧ s'.cpiHandler = s.cpiHandler := by
  obtain ⟨t, hh, hsp', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, heq⟩ :=
    cpiExecTC_ok hsp htp hsrc hmint hdst hauth a0 a1 a2 a3 h
  obtain ⟨e1, e2⟩ := sysInvokeSignedC_fields heq
  exact ⟨e1.trans hsp', e2.trans hh⟩

/-- What a successful `TransferChecked` call did, seen from the state `s` before it: the token program's checks
held, the source's balance went down and the destination's up by exactly `amt`, their total is unchanged, and
no byte changed outside the two balances and the stack below `hi` down to `lo`. -/
def TokenMoved (s s' : SvmState) (lo hi : UInt64) (source mint dest auth : AccountView) (amt : UInt64)
    (dec : UInt8) : Prop :=
  bytesAt s.mem (source + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
  bytesAt s.mem (dest + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
  bytesAt s.mem (source + 120) 32 = bytesAt s.mem (auth + 8) 32 ∧
  s.mem (mint + 132) = dec ∧
  (s'.readU64 (source + 152)).toNat = (s.readU64 (source + 152)).toNat - amt.toNat ∧
  amt.toNat ≤ (s.readU64 (source + 152)).toNat ∧
  (s'.readU64 (dest + 152)).toNat = (s.readU64 (dest + 152)).toNat + amt.toNat ∧
  (s'.readU64 (source + 152)).toNat + (s'.readU64 (dest + 152)).toNat =
    (s.readU64 (source + 152)).toNat + (s.readU64 (dest + 152)).toNat ∧
  (∀ x : UInt64, x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat → Outside x (source + 152) → Outside x (dest + 152) →
    s'.mem x = s.mem x)

/-- lean-svm's `TransferChecked` call from its entry state `S` (the four accounts at `accs`): under the spec it
did what `TokenMoved` says, with its 344-byte frame below the stack pointer; and under Agave's signer rule, if the
caller does not hold the authority's signature, the seed groups passed derive the authority's address. -/
theorem cpiExecTC_transfer {tp source mint dest auth : AccountView} {accs amt sig : UInt64} {dec : UInt8}
    {S s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 344 ≤ S.stackSp.toNat)
    (htp : AboveStack S.stackSp tp) (hsrc : AboveStack S.stackSp source) (hmint : AboveStack S.stackSp mint)
    (hdst : AboveStack S.stackSp dest) (hauth : AboveStack S.stackSp auth)
    (a0 : S.readU64 (accs + 0) = source) (a1 : S.readU64 (accs + 8) = mint) (a2 : S.readU64 (accs + 16) = dest)
    (a3 : S.readU64 (accs + 24) = auth)
    {P : Mem → UInt64 → UInt64 → Prop}
    (hT : TransferCheckedSpecFor P S.cpiHandler K) (hprog : key S (tp + 8) = K)
    (hap : Apart (source + 152) (dest + 152))
    (hmax : S.readU64 (source + 80) ≤ 10485760 ∧ S.readU64 (dest + 80) ≤ 10485760)
    (hP : ∀ m : Mem, (∀ x : UInt64, S.stackSp.toNat ≤ x.toNat → m x = S.mem x) → P m (mint + 88) (S.readU64 (mint + 80)))
    (h : cpiExecTC tp accs amt dec sig S = .ok u s') :
    TokenMoved S s' (S.stackSp - 344) S.stackSp source mint dest auth amt dec ∧
    ∃ t : SvmState, (∀ x : UInt64, x.toNat < (S.stackSp - 344).toNat ∨ S.stackSp.toNat ≤ x.toNat →
        t.mem x = S.mem x) ∧
      ∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners S.cpiHandler cs progId →
        ¬ cs (bytesAt S.mem (auth + 8) 32) →
        ∃ g ∈ decodeSeeds t.mem sig (if sig == 0 then (0 : UInt64) else 1).toNat,
          createProgramAddress g progId = some (bytesAt S.mem (auth + 8) 32) := by
  obtain ⟨t, hh, -, fr, f0, f6, f7, f1, f2, f3, f4, f5, i0, i0l, i1k, i1d, i1l, i2, i2l, i3k, m3k, m3s, heq⟩ :=
    cpiExecTC_ok hsp htp hsrc hmint hdst hauth a0 a1 a2 a3 h
  rw [UInt64.add_zero] at f0
  have hbN : (S.stackSp - 344).toNat + 344 ≤ S.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  refine ⟨invoke_transferChecked hT hh heq htp hsrc hmint hdst hauth fr f0 f1 f2 f3 f4 f5 i0 i0l i1k i1d i1l i2 i2l
    i3k hprog hap hmax hP, t, fr, fun cs progId hA hns => ?_⟩
  have hkey : bytesAt t.mem (auth + 8) 32 = bytesAt S.mem (auth + 8) 32 :=
    frame_bytes fr (by have := hauth.add 8 (by decide); omega)
  rw [← hkey] at hns ⊢
  refine sysInvokeSignedC_signer_derived (hh ▸ hA) heq ?_ hns
  have r : ∀ p, memReadU64 t.mem p = t.readU64 p := fun _ => rfl
  show _ ∈ List.map _ (List.filter _ (decodeMetas t.mem (memReadU64 t.mem (S.stackSp - 344 + 8))
    (memReadU64 t.mem (S.stackSp - 344 + 16)).toNat))
  rw [r, r, f6, f7]
  let m3 : Meta := ⟨t.readU64 (S.stackSp - 344 + 40 + 16 + 16 + 16), t.mem (S.stackSp - 344 + 40 + 16 + 16 + 16 + 8) != 0,
    t.mem (S.stackSp - 344 + 40 + 16 + 16 + 16 + 9) != 0⟩
  have hm : m3 ∈ decodeMetas t.mem (S.stackSp - 344 + 40) (4 : UInt64).toNat := by
    show m3 ∈ decodeMetas t.mem _ 4
    simp only [decodeMetas, List.mem_cons]; right; right; right; left; rfl
  have hs : m3.isSigner = true := by
    show (t.mem (S.stackSp - 344 + 40 + 16 + 16 + 16 + 9) != 0) = true
    simp only [UInt64.add_assoc, UInt64.reduceAdd]; rw [m3s]; decide
  have hk : bytesAt t.mem m3.keyPtr 32 = bytesAt t.mem (auth + 8) 32 := by
    show bytesAt t.mem (t.readU64 (S.stackSp - 344 + 40 + 16 + 16 + 16)) 32 = _
    simp only [UInt64.add_assoc, UInt64.reduceAdd]; rw [m3k]
  exact List.mem_map.mpr ⟨m3, List.mem_filter.mpr ⟨hm, hs⟩, hk⟩

/-- `TokenMoved` seen from an earlier state `s`, which the state `S` the call began in differs from only in the
stack between `lo` and `hi`: the frame grows to cover both. -/
theorem TokenMoved.widen {s S s' : SvmState} {lo2 lo hi : UInt64} {source mint dest auth : AccountView}
    {amt : UInt64} {dec : UInt8}
    (hm : TokenMoved S s' lo2 lo source mint dest auth amt dec)
    (frS : ∀ x : UInt64, x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat → S.mem x = s.mem x)
    (hlo : lo2.toNat ≤ lo.toNat) (hhi : lo.toNat ≤ hi.toNat)
    (hsrc : AboveStack hi source) (hmint : AboveStack hi mint) (hdst : AboveStack hi dest)
    (hauth : AboveStack hi auth) :
    TokenMoved s s' lo2 hi source mint dest auth amt dec := by
  obtain ⟨c1, c2, c3, c4, b1, b2, b3, b4, fr⟩ := hm
  have fb : ∀ a : UInt64, hi.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → bytesAt S.mem a 32 = bytesAt s.mem a 32 :=
    fun a ha => frame_bytes frS (by omega)
  have fw : ∀ a : UInt64, hi.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → S.readU64 a = s.readU64 a :=
    fun a ha => frame_word frS (by omega)
  rw [fb _ (hsrc.add 88 (by decide)), fb _ (hmint.add 8 (by decide))] at c1
  rw [fb _ (hdst.add 88 (by decide)), fb _ (hmint.add 8 (by decide))] at c2
  rw [fb _ (hsrc.add 120 (by decide)), fb _ (hauth.add 8 (by decide))] at c3
  rw [frS _ (Or.inr (hmint.add 132 (by decide)).1)] at c4
  rw [fw _ (hsrc.add 152 (by decide))] at b1 b2 b4
  rw [fw _ (hdst.add 152 (by decide))] at b3 b4
  refine ⟨c1, c2, c3, c4, b1, b2, b3, b4, fun x hx h1 h2 => ?_⟩
  rcases Nat.lt_or_ge x.toNat lo.toNat with hl | hl
  · have hx' : x.toNat < lo2.toNat := by rcases hx with hx | hx <;> omega
    exact (fr x (Or.inl hx') h1 h2).trans (frS x (Or.inl hl))
  · rcases hx with hx | hx
    · exact absurd (Nat.lt_of_lt_of_le hx hlo) (Nat.not_lt.mpr hl)
    · exact (fr x (Or.inr (by omega)) h1 h2).trans (frS x (Or.inr hx))

theorem AboveStack.mono {sp sp' a : UInt64} (ha : AboveStack sp a) (h : sp'.toNat ≤ sp.toNat) :
    AboveStack sp' a := ⟨Nat.le_trans h ha.1, ha.2⟩

/-- lean-svm's `tokenTransferChecked` (no signer seeds), under the token program's spec: what `TokenMoved`
says, with the call's 376 bytes of stack below the stack pointer the only other bytes written. Assumes the
accounts lie above the stack (as the loader places them), the two balances apart, and data lengths within
Solana's limit. -/
theorem tokenTransferChecked_ok {tp source mint dest auth : AccountView} {amt : UInt64} {dec : UInt8}
    {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 376 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hauth : AboveStack s.stackSp auth)
    {P : Mem → UInt64 → UInt64 → Prop}
    (hT : TransferCheckedSpecFor P s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (hap : Apart (source + 152) (dest + 152))
    (hmax : s.readU64 (source + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (hP : ∀ m : Mem, (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → m x = s.mem x) → P m (mint + 88) (s.readU64 (mint + 80)))
    (h : tokenTransferChecked tp source mint dest auth amt dec s = .ok u s') :
    TokenMoved s s' (s.stackSp - 376) s.stackSp source mint dest auth amt dec ∧
      s'.stackSp = s.stackSp - 376 ∧ s'.cpiHandler = s.cpiHandler := by
  have hbN : (s.stackSp - 32).toNat + 32 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 32).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  rw [tokenTransferChecked_eq] at h
  unfold stackAlloc storeU64 at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  have frS : ∀ x : UInt64, x.toNat < (s.stackSp - 32).toNat ∨ s.stackSp.toNat ≤ x.toNat →
      ((((({ s with stackSp := s.stackSp - 32 } : SvmState).writeU64 (s.stackSp - 32 + 0) source).writeU64
        (s.stackSp - 32 + 8) mint).writeU64 (s.stackSp - 32 + 16) dest).writeU64 (s.stackSp - 32 + 24) auth).mem x
        = s.mem x := by
    intro x hx
    rw [← hbN] at hx
    simp (disch := frame_disch) only [m_w64_out]
  have hsp' : (s.stackSp - 32).toNat ≤ s.stackSp.toNat := by omega
  have hm := cpiExecTC_transfer (S := (((({ s with stackSp := s.stackSp - 32 } : SvmState).writeU64
      (s.stackSp - 32 + 0) source).writeU64 (s.stackSp - 32 + 8) mint).writeU64 (s.stackSp - 32 + 16) dest).writeU64
      (s.stackSp - 32 + 24) auth)
    (by simp; omega) (htp.mono hsp') (hsrc.mono hsp') (hmint.mono hsp') (hdst.mono hsp') (hauth.mono hsp')
    (by simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by simp (disch := frame_disch) only [readU64_writeU64_same])
    (by simpa using hT)
    (by rw [← hprog]; unfold key; simp only [UInt64.add_assoc, UInt64.reduceAdd]
        rw [frame_word frS (by have := htp.add 8 (by decide); omega),
          frame_word frS (by have := htp.add 16 (by decide); omega),
          frame_word frS (by have := htp.add 24 (by decide); omega),
          frame_word frS (by have := htp.add 32 (by decide); omega)])
    hap
    (by rw [frame_word frS (by have := hsrc.add 80 (by decide); omega),
          frame_word frS (by have := hdst.add 80 (by decide); omega)]; exact hmax)
    (fun m hm => by
      rw [frame_word frS (by have := hmint.add 80 (by decide); omega)]
      exact hP m fun x hx => (hm x (by simp only [stackSp_writeU64]; omega)).trans (frS x (Or.inr hx)))
    h
  have hf := cpiExecTC_fields (by simp; omega) (htp.mono hsp') (hsrc.mono hsp') (hmint.mono hsp') (hdst.mono hsp')
    (hauth.mono hsp')
    (by simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by simp (disch := frame_disch) only [readU64_writeU64_same]) h
  have e : s.stackSp - 32 - 344 = s.stackSp - 376 := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  have h376 : (s.stackSp - 376).toNat + 376 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have hm1 := hm.1
  simp only [stackSp_writeU64, e] at hm1
  simp only [stackSp_writeU64, cpiHandler_writeU64, e] at hf
  exact ⟨hm1.widen frS (by omega) (by omega) hsrc hmint hdst hauth, hf⟩

/-- lean-svm's `tokenTransferCheckedSigned`, with its private helper replaced by the copy. -/
theorem tokenTransferCheckedSigned_eq (tp src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8) (tag : UInt32)
    (keySeed : Ptr) (bump : UInt8) :
    tokenTransferCheckedSigned tp src mint dst pda amt dec tag keySeed bump = (do
      let sbuf ← stackAlloc 104
      storeU64 sbuf 0  src
      storeU64 sbuf 8  mint
      storeU64 sbuf 16 dst
      storeU64 sbuf 24 pda
      let seedBuf    := sbuf + 32
      let seedsArr   := sbuf + 40
      let signersArr := sbuf + 88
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
      cpiExecTC tp sbuf amt dec signersArr) := by
  unfold tokenTransferCheckedSigned cpiExecTC
  delta_private
  rfl

/-- The 4 bytes of a 32-bit seed, low first. -/
def tagBytes (v : UInt32) : ByteArray := ⟨#[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]⟩

theorem bytesAt_four (m : Mem) (a : UInt64) : bytesAt m a 4 = ⟨#[m a, m (a + 1), m (a + 2), m (a + 3)]⟩ := by
  simp [bytesAt, List.range_succ]

theorem bytesAt_one (m : Mem) (a : UInt64) : bytesAt m a 1 = ⟨#[m a]⟩ := by
  simp [bytesAt]

theorem readU64_mk (s : SvmState) (p : UInt64) : ({ mem := s.mem } : SvmState).readU64 p = s.readU64 p := rfl

section w32
variable {s : SvmState} {b c d : UInt64} {v : UInt32}
theorem m_w32_b0 (h : d = c) : (s.writeU32 (b + c) v).mem (b + d) = v.toUInt8 := by
  subst h; exact (mem_writeU32_bytes s _ v).1
theorem m_w32_b1 (h : d = c + 1) : (s.writeU32 (b + c) v).mem (b + d) = (v >>> 8).toUInt8 := by
  subst h; rw [← UInt64.add_assoc]; exact (mem_writeU32_bytes s _ v).2.1
theorem m_w32_b2 (h : d = c + 2) : (s.writeU32 (b + c) v).mem (b + d) = (v >>> 16).toUInt8 := by
  subst h; rw [← UInt64.add_assoc]; exact (mem_writeU32_bytes s _ v).2.2.1
theorem m_w32_b3 (h : d = c + 3) : (s.writeU32 (b + c) v).mem (b + d) = (v >>> 24).toUInt8 := by
  subst h; rw [← UInt64.add_assoc]; exact (mem_writeU32_bytes s _ v).2.2.2
end w32

theorem bytesAt_writeU32 (s : SvmState) (a : UInt64) (v : UInt32) : bytesAt (s.writeU32 a v).mem a 4 = tagBytes v := by
  obtain ⟨b0, b1, b2, b3⟩ := mem_writeU32_bytes s a v
  rw [bytesAt_four, b0, b1, b2, b3]; rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- lean-svm's `tokenTransferCheckedSigned` (the program signs for `pda` with seeds `[tag, key at keySeed, bump]`),
under the token program's spec: what `TokenMoved` says, with the call's 448 bytes of stack the only other
bytes written. And under Agave's signer rule: if the caller does not hold `pda`'s signature (the case for an
address no key controls), the call succeeded only because `pda` is the address those seeds derive with the
caller's program id. -/
theorem tokenTransferCheckedSigned_ok {tp source mint dest pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tag : UInt32} {keySeed : Ptr} {bump : UInt8} {s s' : SvmState} {u : Unit}
    {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 448 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp keySeed)
    {P : Mem → UInt64 → UInt64 → Prop}
    (hT : TransferCheckedSpecFor P s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (hap : Apart (source + 152) (dest + 152))
    (hmax : s.readU64 (source + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (hP : ∀ m : Mem, (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → m x = s.mem x) → P m (mint + 88) (s.readU64 (mint + 80)))
    (h : tokenTransferCheckedSigned tp source mint dest pda amt dec tag keySeed bump s = .ok u s') :
    TokenMoved s s' (s.stackSp - 448) s.stackSp source mint dest pda amt dec ∧
    (∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners s.cpiHandler cs progId →
      ¬ cs (bytesAt s.mem (pda + 8) 32) →
      createProgramAddress [tagBytes tag, bytesAt s.mem keySeed 32, ⟨#[bump]⟩] progId =
        some (bytesAt s.mem (pda + 8) 32)) ∧
    s'.stackSp = s.stackSp - 448 ∧ s'.cpiHandler = s.cpiHandler := by
  have h448 : (s.stackSp - 448).toNat + 448 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have e : s.stackSp - 104 - 344 = s.stackSp - 448 := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  rw [tokenTransferCheckedSigned_eq] at h
  unfold stackAlloc storeU64 storeU32 storeU8 at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hbN : (s.stackSp - 104).toNat + 104 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 104).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  rw [← e] at h448 ⊢
  generalize s.stackSp - 104 = b at h hbN hbR h448 ⊢
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    simp only [rawStoreU64, rawStoreU32, rawStoreU8, SvmStep.ok.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
  have hsp' : b.toNat ≤ s.stackSp.toNat := by omega
  obtain ⟨S1, hS1, h⟩ : ∃ S1 : SvmState, S1 = _ ∧ cpiExecTC tp b amt dec (b + 88) S1 = .ok u s' := ⟨_, rfl, h⟩
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      b.toNat + 104 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have frS : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → S1.mem x = s.mem x := by
    intro x hx; rw [← hbN] at hx; rw [hS1]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
  have fw : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → S1.readU64 a = s.readU64 a :=
    fun a ha => frame_word frS (by omega)
  have fb : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → bytesAt S1.mem a 32 = bytesAt s.mem a 32 :=
    fun a ha => frame_bytes frS (by omega)
  have hsS : S1.stackSp = b := by rw [hS1]; simp
  have hsp'' : S1.stackSp.toNat ≤ s.stackSp.toNat := hsS ▸ hsp'
  have hf := cpiExecTC_fields (s := S1) (by rw [hS1]; simp; omega) (htp.mono hsp'') (hsrc.mono hsp'')
    (hmint.mono hsp'') (hdst.mono hsp'') (hpda.mono hsp'')
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]) h
  have hm := cpiExecTC_transfer (S := S1) (by rw [hS1]; simp; omega) (htp.mono hsp'') (hsrc.mono hsp'')
    (hmint.mono hsp'') (hdst.mono hsp'') (hpda.mono hsp'')
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (K := K) (by rw [hS1]; simpa using hT)
    (by rw [← hprog]; unfold key; simp only [UInt64.add_assoc, UInt64.reduceAdd]
        rw [fw _ (htp.add 8 (by decide)), fw _ (htp.add 16 (by decide)), fw _ (htp.add 24 (by decide)),
          fw _ (htp.add 32 (by decide))])
    hap (by rw [fw _ (hsrc.add 80 (by decide)), fw _ (hdst.add 80 (by decide))]; exact hmax)
    (fun m hm => by
      rw [fw _ (hmint.add 80 (by decide))]
      exact hP m fun x hx => (hm x (by rw [hsS]; omega)).trans (frS x (Or.inr hx))) h
  have hhS : S1.cpiHandler = s.cpiHandler := by rw [hS1]; simp
  rw [hsS] at hm
  obtain ⟨hm1, t, frT, hpd⟩ := hm
  have hhS' : S1.cpiHandler = s.cpiHandler := by rw [hS1]; simp
  rw [hsS, hhS'] at hf
  refine ⟨hm1.widen frS (by omega) hsp' hsrc hmint hdst hpda, fun cs progId hA hns => ?_, hf⟩
  rw [← fb _ (hpda.add 8 (by decide))] at hns ⊢
  obtain ⟨g, hg, hd⟩ := hpd cs progId (hhS ▸ hA) hns
  have h88 : (b + 88 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_add]; simp; omega
  have frTS : ∀ a : UInt64, b.toNat ≤ a.toNat → t.mem a = S1.mem a := fun a ha => frT a (Or.inr ha)
  have rT : ∀ c : UInt64, c.toNat < 4000 → t.readU64 (b + c) = S1.readU64 (b + c) := fun c hc =>
    readU64_congr fun k hk => frTS _ (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [UInt64.toNat_add, UInt64.toNat_add]; omega)
  simp only [h88, Bool.false_eq_true, ite_false, UInt64.reduceToNat] at hg
  simp only [decodeSeeds, decodeSeedGroup.readU64m, List.mem_singleton, readU64_mk, UInt64.add_assoc,
    UInt64.reduceAdd] at hg
  have peel : ∀ c : UInt64, c.toNat < 4000 → t.readU64 (b + c) = S1.readU64 (b + c) := rT
  rw [peel 88 (by decide), peel 96 (by decide)] at hg
  have r88 : S1.readU64 (b + 88) = b + 40 := by
    rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r96 : S1.readU64 (b + 96) = 3 := by
    rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [r88, r96] at hg
  simp only [UInt64.reduceToNat, decodeSeedGroup, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc,
    UInt64.reduceAdd] at hg
  rw [peel 40 (by decide), peel 48 (by decide), peel 56 (by decide), peel 64 (by decide), peel 72 (by decide),
    peel 80 (by decide)] at hg
  have rs : S1.readU64 (b + 40) = b + 32 ∧ S1.readU64 (b + 48) = 4 ∧ S1.readU64 (b + 56) = keySeed ∧
      S1.readU64 (b + 64) = 32 ∧ S1.readU64 (b + 72) = b + 36 ∧ S1.readU64 (b + 80) = 1 := by
    rw [hS1]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [rs.1, rs.2.1, rs.2.2.1, rs.2.2.2.1, rs.2.2.2.2.1, rs.2.2.2.2.2] at hg
  simp only [UInt64.reduceToNat] at hg
  rw [show min 4 33 = 4 from rfl, show min 32 33 = 32 from rfl, show min 1 33 = 1 from rfl] at hg
  subst hg
  have hsN : S1.stackSp.toNat = b.toNat := by rw [hsS]
  have hk1 : bytesAt t.mem keySeed 32 = bytesAt s.mem keySeed 32 := by
    rw [frame_bytes frT (by have := hks.add 0 (by decide); rw [UInt64.add_zero] at this; omega)]
    exact fb _ (by have := hks.add 0 (by decide); rw [UInt64.add_zero] at this; exact this)
  have hk0 : bytesAt t.mem (b + 32) 4 = tagBytes tag := by
    rw [bytesAt_four]; simp only [UInt64.add_assoc, UInt64.reduceAdd]
    have m : ∀ c : UInt64, c.toNat < 4000 → t.mem (b + c) = S1.mem (b + c) := fun c hc =>
      frTS _ (by rw [UInt64.toNat_add]; omega)
    rw [m 32 (by decide), m 33 (by decide), m 34 (by decide), m 35 (by decide), hS1]
    simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3]
    rfl
  have hk2 : bytesAt t.mem (b + 36) 1 = ⟨#[bump]⟩ := by
    rw [bytesAt_one, frTS _ (by rw [UInt64.toNat_add]; simp; omega), hS1]
    simp (disch := frame_disch) only [m_w64_off, mem_writeU8_self]
  rw [hk0, hk1, hk2] at hd
  exact hd

/-! ## The building blocks a program uses -/

/-- The SPL Token program's id, as four words (lean-svm's `TOKEN_PROG_W*`). -/
def tokenProgramKey : UInt64 × UInt64 × UInt64 × UInt64 :=
  (TOKEN_PROG_W0, TOKEN_PROG_W1, TOKEN_PROG_W2, TOKEN_PROG_W3)

/-- lean-svm's check that an account is the SPL Token program succeeds exactly when its key is that id. -/
theorem checkTokenProg_ok {tp : AccountView} {s s' : SvmState} {u : Unit} (h : checkTokenProg tp s = .ok u s') :
    key s (tp + 8) = tokenProgramKey ∧ s' = s := by
  unfold checkTokenProg loadU64 AccountView.keyPtr at h
  simp only [bind_apply, rawLoadU64_apply, require_apply] at h
  split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
    refine ⟨?_, rfl⟩
    unfold key tokenProgramKey; rw [← h0, ← h1, ← h2, ← h3]; simp [ABI.accKeyOffset]
  · cases h

/-- Move `amount` tokens from `source` to `dest`, `authority` having signed: the token program is checked to
be SPL Token, then called. -/
@[inline] def transferTokens (tokenProg source mint dest authority : AccountView) (amount : UInt64)
    (decimals : UInt8) : SolanaM Unit := do
  checkTokenProg tokenProg
  tokenTransferChecked tokenProg source mint dest authority amount decimals

/-- The same, the program signing for `authority` with seeds `[tag, key at keySeed, bump]`. -/
@[inline] def transferTokensSigned (tokenProg source mint dest authority : AccountView) (amount : UInt64)
    (decimals : UInt8) (tag : UInt32) (keySeed : Ptr) (bump : UInt8) : SolanaM Unit := do
  checkTokenProg tokenProg
  tokenTransferCheckedSigned tokenProg source mint dest authority amount decimals tag keySeed bump

theorem transferTokens_ok {tp source mint dest auth : AccountView} {amt : UInt64} {dec : UInt8}
    {s s' : SvmState} {u : Unit}
    (hsp : 376 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hauth : AboveStack s.stackSp auth)
    {P : Mem → UInt64 → UInt64 → Prop}
    (hT : TransferCheckedSpecFor P s.cpiHandler tokenProgramKey)
    (hap : Apart (source + 152) (dest + 152))
    (hmax : s.readU64 (source + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (hP : ∀ m : Mem, (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → m x = s.mem x) → P m (mint + 88) (s.readU64 (mint + 80)))
    (h : transferTokens tp source mint dest auth amt dec s = .ok u s') :
    TokenMoved s s' (s.stackSp - 376) s.stackSp source mint dest auth amt dec ∧
      s'.stackSp = s.stackSp - 376 ∧ s'.cpiHandler = s.cpiHandler := by
  unfold transferTokens at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hk, hs⟩ := checkTokenProg_ok h1
  rw [hs] at h2
  exact tokenTransferChecked_ok hsp htp hsrc hmint hdst hauth hT hk hap hmax hP h2

theorem transferTokensSigned_ok {tp source mint dest pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tag : UInt32} {keySeed : Ptr} {bump : UInt8} {s s' : SvmState} {u : Unit}
    (hsp : 448 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp keySeed)
    {P : Mem → UInt64 → UInt64 → Prop}
    (hT : TransferCheckedSpecFor P s.cpiHandler tokenProgramKey)
    (hap : Apart (source + 152) (dest + 152))
    (hmax : s.readU64 (source + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (hP : ∀ m : Mem, (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → m x = s.mem x) → P m (mint + 88) (s.readU64 (mint + 80)))
    (h : transferTokensSigned tp source mint dest pda amt dec tag keySeed bump s = .ok u s') :
    TokenMoved s s' (s.stackSp - 448) s.stackSp source mint dest pda amt dec ∧
    (∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners s.cpiHandler cs progId →
      ¬ cs (bytesAt s.mem (pda + 8) 32) →
      createProgramAddress [tagBytes tag, bytesAt s.mem keySeed 32, ⟨#[bump]⟩] progId =
        some (bytesAt s.mem (pda + 8) 32)) ∧
    s'.stackSp = s.stackSp - 448 ∧ s'.cpiHandler = s.cpiHandler := by
  unfold transferTokensSigned at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hk, hs⟩ := checkTokenProg_ok h1
  rw [hs] at h2
  exact tokenTransferCheckedSigned_ok hsp htp hsrc hmint hdst hpda hks hT hk hap hmax hP h2

end Kit
