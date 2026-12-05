import Kit.Pda
import Kit.Lamports
import Kit.Checks

/-!
# SPL Token `TransferChecked`, as a property of the call handler

A program's proof can say what a token transfer did only if the token program's behaviour is assumed: lean-svm
hands calls to `SvmState.cpiHandler`, about which nothing is known. `TransferCheckedSpec` is the assumption,
for a call to the token program with opcode 12 and account infos `[source, mint, destination, authority]`:
when the handler lets it succeed,

* the checks the token program makes held: the source and destination are accounts of the mint passed (their
  data's first 32 bytes are the mint's key), the source's owner (data bytes 32..64) is the authority's key,
  the decimals given are the mint's (its data byte 44), both accounts are writable and at least 165 bytes,
  the source holds at least the amount and the destination's balance does not overflow;
* its only effect is to take the amount from the source's balance (data bytes 64..72) and add it to the
  destination's.

These are the rules lean-amm's `RefineRuntime.handler` checks executably before lean-svm's token model runs
(which itself checks none of them but makes the same move), and which agreed with Agave and the real token
programs in the refinement check. The authority's signature is the signer rule's business (`Kit.Pda`).
Delegates, frozen accounts, the Token-2022 owner check and its extensions are not modelled: a handler meeting
this spec refuses what it does not describe.

`sysInvokeSignedC_transferChecked`: when such a call succeeds through `sysInvokeSignedC`, the checks held of the
caller's memory, the two balances moved by exactly the amount with their total unchanged, and no other byte
of memory changed. It assumes the two balances are apart in memory and the two accounts' data lengths are within
Solana's 10 MiB limit (so the runtime's write-back window, the length plus 10,240, does not wrap).
-/

namespace Kit

open LeanSVM

/-- The word at `a`. -/
def rd (mem : Mem) (a : UInt64) : UInt64 := ({ mem := mem } : SvmState).readU64 a

/-- What a successful `TransferChecked` of the call `inv` with these infos checked and did (`m'` is the
memory the handler proposes). -/
def TransferCheckedDone (mem : Mem) (inv : CpiInvocation) (src mint dst auth : CpiAccountInfo) (m' : Mem) :
    Prop :=
  bytesAt mem src.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧ bytesAt mem dst.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧
  bytesAt mem (src.dataPtr + 32) 32 = bytesAt mem auth.keyPtr 32 ∧ mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9) ∧
  src.isWritable = true ∧ dst.isWritable = true ∧ 165 ≤ src.dataLen ∧ 165 ≤ dst.dataLen ∧
  (rd mem (inv.dataPtr + 1)).toNat ≤ (rd mem (src.dataPtr + 64)).toNat ∧
  (rd mem (dst.dataPtr + 64)).toNat + (rd mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
  m' = ((({ mem := mem } : SvmState).writeU64 (src.dataPtr + 64)
        (rd mem (src.dataPtr + 64) - rd mem (inv.dataPtr + 1))).writeU64 (dst.dataPtr + 64)
        (rd mem (dst.dataPtr + 64) + rd mem (inv.dataPtr + 1))).mem

/-- The token program's `TransferChecked`, as a property of a call handler. -/
def TransferCheckedSpecFor (P : Mem → UInt64 → UInt64 → Prop) (h : Mem → CpiInvocation → UInt64 × Mem)
    (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  ∀ mem inv src mint dst auth rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 10 ≤ inv.dataLen → mem inv.dataPtr = 12 →
    inv.infos = src :: mint :: dst :: auth :: rest → P mem mint.dataPtr mint.dataLen → (h mem inv).1 = 0 →
    TransferCheckedDone mem inv src mint dst auth (h mem inv).2

/-- The spec for every mint. `TransferCheckedSpecFor P` asks it only for mints whose data satisfy `P` (given the
memory, the mint's data pointer and its length): a weaker assumption, for token programs that behave as
described only for some mints (Token-2022, for mints without fee or hook extensions). -/
abbrev TransferCheckedSpec (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) :
    Prop := TransferCheckedSpecFor (fun _ _ _ => True) h tokenProgram

private theorem writable_balance {m' : Mem} {info : CpiAccountInfo} {infos : List CpiAccountInfo} {k : UInt64}
    (hin : info ∈ infos) (hw : info.isWritable = true) (hl : 165 ≤ info.dataLen)
    (hmax : info.dataLen ≤ 10485760) (hk : k < 8) :
    cpiAddrWritable m' infos (info.dataPtr + 64 + k) = true := by
  unfold cpiAddrWritable
  rw [List.any_eq_true]
  refine ⟨info, hin, ?_⟩
  unfold cpiAccountWritable
  have e : info.dataPtr + 64 + k - info.dataPtr = 64 + k := by
    rw [UInt64.add_assoc, UInt64.add_comm, UInt64.add_sub_cancel]
  simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false, e, Bool.or_eq_true, decide_eq_true_eq]
  right
  split
  · split <;> addr_omega
  · addr_omega

/-- A `TransferChecked` call that succeeds through `sysInvokeSignedC`, under the spec: the token program's
checks held of the caller's memory, the source's balance went down and the destination's up by exactly the
amount, their total is unchanged, and no byte outside the two balances changed. -/
theorem sysInvokeSignedC_transferChecked {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    {tokenProgram : UInt64 × UInt64 × UInt64 × UInt64} {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo}
    {rest : List CpiAccountInfo} {P : Mem → UInt64 → UInt64 → Prop}
    (hT : TransferCheckedSpecFor P s.cpiHandler tokenProgram)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hinv : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)
    (hprog : key s inv.progKeyPtr = tokenProgram) (hlen : 10 ≤ inv.dataLen)
    (hop : s.mem inv.dataPtr = 12) (hinfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hap : Apart (src.dataPtr + 64) (dst.dataPtr + 64))
    (hmax : src.dataLen ≤ 10485760 ∧ dst.dataLen ≤ 10485760) (hP : P s.mem mint.dataPtr mint.dataLen) :
    bytesAt s.mem src.dataPtr 32 = bytesAt s.mem mint.keyPtr 32 ∧
    bytesAt s.mem dst.dataPtr 32 = bytesAt s.mem mint.keyPtr 32 ∧
    bytesAt s.mem (src.dataPtr + 32) 32 = bytesAt s.mem auth.keyPtr 32 ∧
    s.mem (mint.dataPtr + 44) = s.mem (inv.dataPtr + 9) ∧
    (s'.readU64 (src.dataPtr + 64)).toNat =
      (s.readU64 (src.dataPtr + 64)).toNat - (s.readU64 (inv.dataPtr + 1)).toNat ∧
    (s.readU64 (inv.dataPtr + 1)).toNat ≤ (s.readU64 (src.dataPtr + 64)).toNat ∧
    (s'.readU64 (dst.dataPtr + 64)).toNat =
      (s.readU64 (dst.dataPtr + 64)).toNat + (s.readU64 (inv.dataPtr + 1)).toNat ∧
    (s'.readU64 (src.dataPtr + 64)).toNat + (s'.readU64 (dst.dataPtr + 64)).toNat =
      (s.readU64 (src.dataPtr + 64)).toNat + (s.readU64 (dst.dataPtr + 64)).toNat ∧
    (∀ x, Outside x (src.dataPtr + 64) → Outside x (dst.dataPtr + 64) → s'.mem x = s.mem x) := by
  obtain ⟨hd, ha, hb⟩ := hap
  unfold sysInvokeSignedC at h
  split at h
  · cases h
  · dsimp only at h
    rw [← hinv] at h
    split at h
    · rename_i hrc; simp only [SvmStep.ok.injEq] at h; rw [h.1] at hrc; simp at hrc
    · rename_i hrc
      have h0 : (s.cpiHandler s.mem inv).1 = 0 := by simpa using hrc
      obtain ⟨hm1, hm2, how, hdec, hws, hwd, hls, hld, hle, hov, hm'⟩ :=
        hT s.mem inv src mint dst auth rest hprog hlen hop hinfos hP h0
      simp only [SvmStep.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      -- the state the handler proposes, as an `SvmState`
      generalize hp : (s.cpiHandler s.mem inv).2 = m' at hm' ⊢
      have hs : ({ mem := s.mem } : SvmState).readU64 = s.readU64 := rfl
      simp only [rd, hs] at hle hov hm'
      have hsrcIn : src ∈ inv.infos := by rw [hinfos]; simp
      have hdstIn : dst ∈ inv.infos := by rw [hinfos]; simp
      -- the two balances are read from the proposed memory
      have rdSrc : ({ s with mem := fun a => if cpiAddrWritable m' inv.infos a then m' a else s.mem a } : SvmState).readU64
          (src.dataPtr + 64) = ({ mem := m' } : SvmState).readU64 (src.dataPtr + 64) :=
        readU64_congr fun k hk => by simp [writable_balance hsrcIn hws hls hmax.1 hk]
      have rdDst : ({ s with mem := fun a => if cpiAddrWritable m' inv.infos a then m' a else s.mem a } : SvmState).readU64
          (dst.dataPtr + 64) = ({ mem := m' } : SvmState).readU64 (dst.dataPtr + 64) :=
        readU64_congr fun k hk => by simp [writable_balance hdstIn hwd hld hmax.2 hk]
      have vSrc : ({ mem := m' } : SvmState).readU64 (src.dataPtr + 64) =
          s.readU64 (src.dataPtr + 64) - s.readU64 (inv.dataPtr + 1) := by
        rw [hm']
        exact (readU64_writeU64_disjoint _ _ _ _ hd.symm hb ha).trans (readU64_writeU64_same _ _ _)
      have vDst : ({ mem := m' } : SvmState).readU64 (dst.dataPtr + 64) =
          s.readU64 (dst.dataPtr + 64) + s.readU64 (inv.dataPtr + 1) := by
        rw [hm']; exact readU64_writeU64_same _ _ _
      rw [rdSrc, rdDst, vSrc, vDst, sub_toNat hle, add_toNat hov]
      refine ⟨hm1, hm2, how, hdec, rfl, hle, rfl, by omega, fun x hx1 hx2 => ?_⟩
      show (if cpiAddrWritable m' inv.infos x then m' x else s.mem x) = s.mem x
      split
      · rw [hm', mem_writeU64_outside _ _ _ _ hb hx2, mem_writeU64_outside _ _ _ _ ha hx1]
      · rfl

end Kit
