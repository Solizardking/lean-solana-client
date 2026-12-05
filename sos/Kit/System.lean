import Kit.TokenMint

/-!
# A zero-byte `Allocate`, signed: proof that a program can sign for an address

The System program's `Allocate` (opcode 8) of 0 bytes changes nothing, but Agave lets it succeed only if the
account signed: when a program asks it with seeds, its success under `AgaveSigners` shows the account is the
address those seeds derive (unless the account signed the transaction). lean-amm's `openCore` uses this to
prove a pool's authority is its own.

`AllocateZeroSpec` is the assumption about the handler: a successful call to the System program (id all zero)
with data `[8, 0, 0, 0]` and a space of 0 proposes no change to memory but in the account's info record (which
the caller lays out on its stack). `systemAllocateSigned_ok` follows lean-svm's helper byte by byte.
-/

namespace Kit

open LeanSVM LeanSVM.CPI

def AllocateZeroSpec (h : Mem → CpiInvocation → UInt64 × Mem) : Prop :=
  ∀ mem inv acc rest, key { mem := mem } inv.progKeyPtr = (0, 0, 0, 0) → 12 ≤ inv.dataLen →
    mem inv.dataPtr = 8 → mem (inv.dataPtr + 1) = 0 → mem (inv.dataPtr + 2) = 0 → mem (inv.dataPtr + 3) = 0 →
    rd mem (inv.dataPtr + 4) = 0 → inv.infos = acc :: rest → (h mem inv).1 = 0 →
    ∀ x : UInt64, x.toNat < acc.infoPtr.toNat ∨ acc.infoPtr.toNat + 56 ≤ x.toNat → (h mem inv).2 x = mem x

/-- lean-svm's `systemAllocateSigned`, its private seed writer inlined. -/
def sysAllocCopy (sysProg pdaAcc : AccountView) (space : UInt64) (tagU32 : UInt32) (keySeedPtr : Ptr)
    (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 200
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  storeU32 data 0 8
  storeU64 data 4 space
  writeMeta metas pdaAcc 1 1
  writeAccountInfo infos pdaAcc
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 tagU32
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 keySeedPtr
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

theorem systemAllocateSigned_eq (sysProg pdaAcc : AccountView) (space : UInt64) (tag : UInt32) (keySeed : Ptr)
    (bump : UInt8) :
    systemAllocateSigned sysProg pdaAcc space tag keySeed bump = sysAllocCopy sysProg pdaAcc space tag keySeed bump := by
  unfold systemAllocateSigned sysAllocCopy
  delta_private
  rfl

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- lean-svm's `systemAllocateSigned` of 0 bytes for `pda`, signed with seeds `[tag, key at keySeed, bump]`: under
`AllocateZeroSpec` it changes nothing outside its 200 bytes of stack; under Agave's signer rule, unless the caller
holds `pda`'s signature, `pda` is the address those seeds derive with the caller's program id. -/
theorem systemAllocateSigned_ok {sys pda : AccountView} {tag : UInt32} {keySeed : Ptr} {bump : UInt8}
    {s s' : SvmState} {u : Unit}
    (hsp : 200 ≤ s.stackSp.toNat)
    (hsys : AboveStack s.stackSp sys) (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp keySeed)
    (hA0 : AllocateZeroSpec s.cpiHandler) (hkey : key s (sys + 8) = (0, 0, 0, 0))
    (h : systemAllocateSigned sys pda 0 tag keySeed bump s = .ok u s') :
    s'.stackSp = s.stackSp - 200 ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, x.toNat < (s.stackSp - 200).toNat ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    (∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners s.cpiHandler cs progId →
      ¬ cs (bytesAt s.mem (pda + 8) 32) →
      createProgramAddress [tagBytes tag, bytesAt s.mem keySeed 32, ⟨#[bump]⟩] progId =
        some (bytesAt s.mem (pda + 8) 32)) := by
  have hbN : (s.stackSp - 200).toNat + 200 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 200).toNat + 200 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 200).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hsys; omega
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 200).toNat ∨ (s.stackSp - 200).toNat + 200 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  obtain ⟨hp80, hp80'⟩ := fact _ hpda 80 (by decide)
  have xp1 := hx _ hpda 1 (by decide); have xp2 := hx _ hpda 2 (by decide); have xp3 := hx _ hpda 3 (by decide)
  rw [systemAllocateSigned_eq] at h
  unfold sysAllocCopy writeMeta writeAccountInfo writeInstruction storeU64 storeU8 storeU32 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  generalize hb : s.stackSp - 200 = b at h hbN hbR hp80 hp80' xp1 xp2 xp3 ⊢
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
  obtain ⟨t, ht, heq⟩ : ∃ t : SvmState, t = _ ∧ sysInvokeSignedC b (b + 56) 1 (b + 184) 1 t = .ok 0 s1 :=
    ⟨_, rfl, heq⟩
  have tH : t.cpiHandler = s.cpiHandler := by rw [ht]; simp only [cpiHandler_writeU64, cpiHandler_writeU8,
    cpiHandler_writeU32]
  have tS : t.stackSp = b := by rw [ht]; simp only [stackSp_writeU64, stackSp_writeU8, stackSp_writeU32]
  have frT : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x := by
    intro x hx; rw [← hbN] at hx; rw [ht]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
  have rT : ∀ c : UInt64, c.toNat < 4000 → t.readU64 (b + c) = t.readU64 (b + c) := fun _ _ => rfl
  have F : ∀ c v : UInt64, t.readU64 (b + c) = v → memReadU64 t.mem (b + c) = v := fun _ _ e => e
  have r0 : t.readU64 (b + 0) = sys + 8 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [UInt64.add_zero] at r0
  have r8 : t.readU64 (b + 8) = b + 40 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r16 : t.readU64 (b + 16) = 1 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r24 : t.readU64 (b + 24) = b + 112 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r32 : t.readU64 (b + 32) = 12 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r116 : t.readU64 (b + 116) = 0 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have m112 : t.mem (b + 112) = 8 ∧ t.mem (b + 113) = 0 ∧ t.mem (b + 114) = 0 ∧ t.mem (b + 115) = 0 := by
    rw [ht]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3];
       decide)
  have r40 : t.readU64 (b + 40) = pda + 8 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have m49 : t.mem (b + 49) = 1 := by
    rw [ht]; simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, mem_writeU8_self]
  -- the handler changed nothing outside the info record on the stack
  have hinv : (decodeCpiInvocation t.mem b (b + 56) 1 (b + 184) 1).infos = decodeCpiInfos t.mem (b + 56) 1 := rfl
  simp only [decodeCpiInfos] at hinv
  obtain ⟨h0, hs1⟩ := sysInvoke_ran heq
  have hA0' : AllocateZeroSpec t.cpiHandler := by rw [tH]; exact hA0
  have hm := hA0' t.mem _ _ [] (by
      show key t (memReadU64 t.mem b) = _
      rw [show memReadU64 t.mem b = t.readU64 b from rfl, r0, ← hkey]; unfold key
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rw [frame_word frT (by have := hsys.add 8 (by decide); omega),
        frame_word frT (by have := hsys.add 16 (by decide); omega),
        frame_word frT (by have := hsys.add 24 (by decide); omega),
        frame_word frT (by have := hsys.add 32 (by decide); omega)])
    (by show 12 ≤ memReadU64 t.mem (b + 32); rw [F _ _ r32]; decide)
    (by show t.mem (memReadU64 t.mem (b + 24)) = 8; rw [F _ _ r24]; exact m112.1)
    (by show t.mem (memReadU64 t.mem (b + 24) + 1) = 0; rw [F _ _ r24, UInt64.add_assoc]; exact m112.2.1)
    (by show t.mem (memReadU64 t.mem (b + 24) + 2) = 0; rw [F _ _ r24, UInt64.add_assoc]; exact m112.2.2.1)
    (by show t.mem (memReadU64 t.mem (b + 24) + 3) = 0; rw [F _ _ r24, UInt64.add_assoc]; exact m112.2.2.2)
    (by show t.readU64 (memReadU64 t.mem (b + 24) + 4) = 0; rw [F _ _ r24, UInt64.add_assoc]; exact r116)
    hinv (by simpa using h0)
  refine ⟨by rw [hs1]; exact tS, by rw [hs1]; exact tH, fun x hx => ?_, fun cs progId hA hns => ?_⟩
  · rw [hs1]; show (if _ then _ else _) = _
    have hx' : x.toNat < (b + 56).toNat ∨ (b + 56).toNat + 56 ≤ x.toNat := by
      rw [UInt64.toNat_add]; simp; omega
    split
    · rw [hm x hx']; exact frT x hx
    · exact frT x hx
  · have hkey' : bytesAt t.mem (pda + 8) 32 = bytesAt s.mem (pda + 8) 32 :=
      frame_bytes frT (by have := hpda.add 8 (by decide); omega)
    rw [← hkey'] at hns ⊢
    obtain ⟨g, hg, hd⟩ := sysInvokeSignedC_signer_derived (s := t) (by rw [tH]; exact hA) heq (by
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
      have hk : bytesAt t.mem m0.keyPtr 32 = bytesAt t.mem (pda + 8) 32 := by
        show bytesAt t.mem (t.readU64 (b + 40)) 32 = _; rw [r40]
      exact List.mem_map.mpr ⟨m0, List.mem_filter.mpr ⟨hm0, hs⟩, hk⟩) hns
    have rd : ∀ c : UInt64, t.readU64 (b + c) = t.readU64 (b + c) := fun _ => rfl
    simp only [UInt64.reduceToNat] at hg
    simp only [decodeSeeds, decodeSeedGroup.readU64m, List.mem_singleton, readU64_mk, UInt64.add_assoc,
      UInt64.reduceAdd] at hg
    have rs : t.readU64 (b + 184) = b + 136 ∧ t.readU64 (b + 192) = 3 ∧ t.readU64 (b + 136) = b + 128 ∧
        t.readU64 (b + 144) = 4 ∧ t.readU64 (b + 152) = keySeed ∧ t.readU64 (b + 160) = 32 ∧
        t.readU64 (b + 168) = b + 132 ∧ t.readU64 (b + 176) = 1 := by
      rw [ht]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := rs
    rw [e1, e2] at hg
    simp only [UInt64.reduceToNat, decodeSeedGroup, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc,
      UInt64.reduceAdd] at hg
    rw [e3, e4, e5, e6, e7, e8] at hg
    simp only [UInt64.reduceToNat] at hg
    rw [show min 4 33 = 4 from rfl, show min 32 33 = 32 from rfl, show min 1 33 = 1 from rfl] at hg
    subst hg
    have hk1 : bytesAt t.mem keySeed 32 = bytesAt s.mem keySeed 32 :=
      frame_bytes frT (by have := hks.add 0 (by decide); rw [UInt64.add_zero] at this; omega)
    have hk0 : bytesAt t.mem (b + 128) 4 = tagBytes tag := by
      rw [bytesAt_four]; simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rw [ht]
      simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3]
      rfl
    have hk2 : bytesAt t.mem (b + 132) 1 = ⟨#[bump]⟩ := by
      rw [bytesAt_one, ht]
      simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, mem_writeU8_self]
    rw [hk0, hk1, hk2] at hd
    exact hd

end Kit
