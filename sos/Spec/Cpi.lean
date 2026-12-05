import Spec.Calls

/-!
# What a called program sees

`sol_invoke_signed_c` gives the CPI handler (`SvmState.cpiHandler`) the whole memory and an invocation made of
raw pointers: to the instruction's program id, account metas and data, to the account infos, to the signer
seeds. A build and its source lay these out at different addresses (each in its own stack buffers), so the two
can agree only for a handler that looks through the pointers rather than at them:

`CpiSeesContents h`: for two memories equal from `inputStart` up (the accounts) and two invocations with the
same contents (`cpiView`: the program id's 32 bytes; each meta's key bytes and flags; the data bytes; each
account info's fields but its own address; the seeds' bytes), `h` answers the same code, proposes the same
memory from `inputStart` up, and the same new length for each account info.

This is what Agave's runtime does: `cpi_common` translates the instruction (program id, metas by the keys they
point to, data bytes) and the signer seeds into owned values, matches the account infos to the caller's
accounts by key, and runs the callee on the accounts' bytes; what comes back is written into the accounts, and
each info's `data_len` field is updated with the account's new length. Nothing depends on where in the caller's
stack the structures were. lean-svm's `defaultCpiHandler` is meant in the same way (it reads the token and system
instructions through the pointers); proving it of that function is left out here.

`invoke_agree`: two calls of `sysInvokeSignedC` on memories agreeing from `inputStart` up, with invocations of
the same contents and account infos in the stack, return the same code and leave memories agreeing from
`inputStart` up.
-/

namespace Spec
open LeanSVM

/-- `n` bytes from `p`. -/
def bytesAt (mem : UInt64 → UInt8) (p : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => mem (p + i.toUInt64)

/-- Each 16-byte `SolAccountMeta`: its key's bytes, writable and signer flags. -/
def metaView (mem : UInt64 → UInt8) (metasPtr metasLen : UInt64) : List (List UInt8 × UInt8 × UInt8) :=
  (List.range metasLen.toNat).map fun i =>
    let m := metasPtr + 16 * i.toUInt64
    (bytesAt mem (memReadU64 mem m) 32, mem (m + 8), mem (m + 9))

/-- Each signer's seeds (`SolSignerSeedsC` array of `SolSignerSeedC` arrays): their bytes. -/
def seedView (mem : UInt64 → UInt8) (seedsPtr seedsLen : UInt64) : List (List (List UInt8)) :=
  (List.range seedsLen.toNat).map fun i =>
    let ss := seedsPtr + 16 * i.toUInt64
    (List.range (memReadU64 mem (ss + 8)).toNat).map fun j =>
      let sd := memReadU64 mem ss + 16 * j.toUInt64
      bytesAt mem (memReadU64 mem sd) (memReadU64 mem (sd + 8)).toNat

/-- An account info, but for its own address. -/
def infoView (i : CpiAccountInfo) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Bool × Bool :=
  (i.keyPtr, i.lamportsPtr, i.dataLen, i.dataPtr, i.ownerPtr, i.isSigner, i.isWritable)

/-- What a called program sees of an invocation. -/
def cpiView (mem : UInt64 → UInt8) (inv : CpiInvocation) :=
  (bytesAt mem inv.progKeyPtr 32, metaView mem inv.metasPtr inv.metasLen, bytesAt mem inv.dataPtr inv.dataLen.toNat,
    inv.infos.map infoView, seedView mem inv.seedsPtr inv.seedsLen)

/-- The new lengths a proposal gives the account infos (read from each info's `data_len` field). -/
def newLens (p : UInt64 → UInt8) (infos : List CpiAccountInfo) : List UInt64 :=
  infos.map fun i => memReadU64 p (i.infoPtr + 16)

def CpiSeesContents (h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : Prop :=
  ∀ (m1 m2 : UInt64 → UInt8) (inv1 inv2 : CpiInvocation), (∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1 a = m2 a) →
    cpiView m1 inv1 = cpiView m2 inv2 →
    (h m1 inv1).1 = (h m2 inv2).1 ∧ (∀ a : UInt64, inputStart.toNat ≤ a.toNat → (h m1 inv1).2 a = (h m2 inv2).2 a) ∧
    newLens (h m1 inv1).2 inv1.infos = newLens (h m2 inv2).2 inv2.infos

theorem accountWritable_eq {p1 p2 : UInt64 → UInt8} {i1 i2 : CpiAccountInfo} {a : UInt64}
    (hv : infoView i1 = infoView i2) (hl : memReadU64 p1 (i1.infoPtr + 16) = memReadU64 p2 (i2.infoPtr + 16))
    (ha : inputStart.toNat ≤ a.toNat) (h1 : i1.infoPtr.toNat + 24 ≤ inputStart.toNat)
    (h2 : i2.infoPtr.toNat + 24 ≤ inputStart.toNat) :
    cpiAccountWritable p1 i1 a = cpiAccountWritable p2 i2 a := by
  simp only [infoView, Prod.mk.injEq] at hv
  obtain ⟨-, el, ed, edp, eo, -, ew⟩ := hv
  have off : ∀ (q : UInt64), q.toNat + 24 ≤ inputStart.toNat → ¬ (a - (q + 16) < 8) := by
    intro q hq hlt
    have := UInt64.lt_iff_toNat_lt.mp hlt
    rw [UInt64.toNat_sub_of_le] at this
    · rw [UInt64.toNat_add] at this; simp at this; omega
    · apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_add]; simp; omega
  unfold cpiAccountWritable
  simp only [el, ed, edp, eo, ew, hl, off _ h1, off _ h2, decide_false, Bool.or_false]

theorem addrWritable_eq {p1 p2 : UInt64 → UInt8} {a : UInt64} (ha : inputStart.toNat ≤ a.toNat) :
    ∀ (is1 is2 : List CpiAccountInfo), is1.map infoView = is2.map infoView → newLens p1 is1 = newLens p2 is2 →
    (∀ i ∈ is1, i.infoPtr.toNat + 24 ≤ inputStart.toNat) → (∀ i ∈ is2, i.infoPtr.toNat + 24 ≤ inputStart.toNat) →
    cpiAddrWritable p1 is1 a = cpiAddrWritable p2 is2 a
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hv, _, _, _ => by simp at hv
  | _ :: _, [], hv, _, _, _ => by simp at hv
  | i1 :: r1, i2 :: r2, hv, hl, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq, newLens] at hv hl
    unfold cpiAddrWritable
    simp only [List.any_cons]
    rw [accountWritable_eq hv.1 hl.1 ha (h1 i1 (by simp)) (h2 i2 (by simp))]
    congr 1
    exact addrWritable_eq ha r1 r2 hv.2 hl.2 (fun i hi => h1 i (by simp [hi])) (fun i hi => h2 i (by simp [hi]))

/-- Two invocations with the same contents, on memories agreeing from `inputStart` up: the same code, and
memories still agreeing from `inputStart` up (nothing else of the states changes). -/
theorem invoke_agree {s1 s2 : SvmState} {ix1 ip1 il1 sp1 sl1 ix2 ip2 il2 sp2 sl2 : UInt64}
    (hH : CpiSeesContents s1.cpiHandler) (hh : s1.cpiHandler = s2.cpiHandler) (hag : AgreeFrom inputStart s1 s2)
    (hpre : (ix1 == 0 || (il1 != 0 && ip1 == 0) || il1 > 255) = (ix2 == 0 || (il2 != 0 && ip2 == 0) || il2 > 255))
    (hv : cpiView s1.mem (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1) =
      cpiView s2.mem (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2))
    (hs1 : ∀ i ∈ (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat)
    (hs2 : ∀ i ∈ (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat) :
    ∃ rc t1 t2, sysInvokeSignedC ix1 ip1 il1 sp1 sl1 s1 = .ok rc t1 ∧ sysInvokeSignedC ix2 ip2 il2 sp2 sl2 s2 = .ok rc t2 ∧
      AgreeFrom inputStart t1 t2 ∧ { s1 with mem := t1.mem } = t1 ∧ { s2 with mem := t2.mem } = t2 := by
  unfold sysInvokeSignedC
  rw [hpre]
  split
  · exact ⟨1, s1, s2, rfl, rfl, hag, rfl, rfl⟩
  · obtain ⟨hrc, hmem, hlen⟩ := hH s1.mem s2.mem _ _ hag hv
    have hv4 := congrArg (fun x => x.2.2.2.1) hv
    have key : ∀ r1 r2 : UInt64 × (UInt64 → UInt8), r1.1 = r2.1 →
        (∀ a : UInt64, inputStart.toNat ≤ a.toNat → r1.2 a = r2.2 a) →
        newLens r1.2 (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1).infos =
          newLens r2.2 (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2).infos →
        ∃ rc t1 t2,
          (if (r1.1 != 0) = true then SvmStep.ok r1.1 s1 else SvmStep.ok 0 { s1 with mem := (fun a =>
            if (cpiAddrWritable r1.2 (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1).infos a = true) then r1.2 a
            else s1.mem a) }) = .ok rc t1 ∧
          (if (r2.1 != 0) = true then SvmStep.ok r2.1 s2 else SvmStep.ok 0 { s2 with mem := (fun a =>
            if (cpiAddrWritable r2.2 (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2).infos a = true) then r2.2 a
            else s2.mem a) }) = .ok rc t2 ∧
          AgreeFrom inputStart t1 t2 ∧ { s1 with mem := t1.mem } = t1 ∧ { s2 with mem := t2.mem } = t2 := by
      rintro ⟨rc1, p1⟩ ⟨rc2, p2⟩ hrc hmem hlen
      simp only at hrc hmem hlen ⊢
      subst hrc
      split
      · exact ⟨_, s1, s2, rfl, rfl, hag, rfl, rfl⟩
      · refine ⟨0, _, _, rfl, rfl, ?_, rfl, rfl⟩
        intro a ha
        simp only
        rw [addrWritable_eq ha _ _ hv4 hlen hs1 hs2]
        split
        · exact hmem a ha
        · exact hag a ha
    exact key _ _ (hrc.trans (by rw [hh])) (fun a ha => (hmem a ha).trans (by rw [hh])) (hlen.trans (by rw [hh]))

end Spec
