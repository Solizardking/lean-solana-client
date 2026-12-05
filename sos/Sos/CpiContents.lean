import Spec.Cpi
import Sos.MemLemmas

/-!
# Calls to other programs that see contents, not addresses (Musebook Solana Kit)

lean-solana-kit's `Spec.CpiSeesContents` asks a CPI handler, on two memories agreeing from `inputStart` up and two
invocations with the same contents, for the same code, the same accounts, and the same new length in every account
info, *whatever the code*. lean-svm's own `defaultCpiHandler` does not have that property
(`not_seesContents_default`): when a call fails it hands back the caller's memory untouched, and the "new length"
of an info is then read from the caller's stack, where the two layouts differ. Agave discards a failed call's
memory, so nothing real depends on those bytes; the hypothesis is simply stronger than needed.

`CpiRespects` is the weaker hypothesis that suffices (`invoke_agree_wf`, the counterpart of `Spec.invoke_agree`):
the same code always; the same accounts and new lengths only when the code is 0; and only for invocations as a
caller actually lays them out (`WF`: account infos a 56-byte array in the stack whose length words hold their
lengths, account pointers into the input region, instruction data in the stack). `default_respects` proves that
lean-svm's `defaultCpiHandler` (System Transfer / Allocate / Assign; SPL Token and Token-2022 TransferChecked /
MintTo / Burn / InitializeAccount3) satisfies it: a proof about a build that calls other programs can now be
instantiated with the executable handler instead of resting on a hypothesis that handler fails.
-/

namespace Sos.Cpi
open LeanSVM Spec

/-! ## The kit's hypothesis fails for lean-svm's handler -/

/-- A counter-example: two memories equal everywhere but at address 16 (in the stack), an invocation of the
System program with no data (so the call fails with code 1) and one account info at address 0. -/
theorem not_seesContents_default : ¬ CpiSeesContents defaultCpiHandler := by
  intro h
  let i : CpiAccountInfo := ⟨0, inputStart, inputStart + 64, 0, inputStart + 80, inputStart + 32, false, false⟩
  let inv : CpiInvocation := ⟨0x1000, 0, 0, 0, 0, [i], 0, 0⟩
  have hv : cpiView (fun _ => 0) inv = cpiView (fun a => if a = 16 then 1 else 0) inv := by
    have hb : ∀ k ∈ List.range 32, (0x1000 : UInt64) + k.toUInt64 ≠ 16 := by
      intro k hk e
      simp only [List.mem_range] at hk
      have := congrArg UInt64.toNat e
      rw [UInt64.toNat_add] at this; simp at this; omega
    simp only [cpiView, bytesAt, metaView, seedView, inv, Prod.mk.injEq, UInt64.toNat_zero, List.range_zero,
      List.map_nil, and_true]
    exact List.map_congr_left (fun k hk => by simp [hb k hk])
  have hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → (fun _ => (0:UInt8)) a = (fun a => if a = 16 then 1 else 0) a := by
    intro a ha
    have : a ≠ 16 := by intro e; subst e; simp [inputStart] at ha
    simp [this]
  have := (h (fun _ => 0) (fun a => if a = 16 then 1 else 0) inv inv hag hv).2.2
  revert this
  simp only [newLens, inv, i, defaultCpiHandler]
  decide

/-- The same counter-example with the account info laid out as Agave serializes it (owner at key + 32, lamports
at key + 64, data at key + 80, the key in the input region, the info in the stack): the extra premise lean-amm's
version of the hypothesis adds (`SerialInfo`) does not rescue it. -/
theorem not_seesContents_default_serial :
    ¬ (∀ (m1 m2 : Mem) (inv1 inv2 : CpiInvocation), (∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1 a = m2 a) →
      cpiView m1 inv1 = cpiView m2 inv2 →
      (∀ i ∈ inv1.infos, i.ownerPtr = i.keyPtr + 32 ∧ i.lamportsPtr = i.keyPtr + 64 ∧ i.dataPtr = i.keyPtr + 80 ∧
        inputStart.toNat ≤ i.keyPtr.toNat ∧ i.keyPtr.toNat + 128 < 2 ^ 64 ∧ i.infoPtr.toNat + 24 ≤ inputStart.toNat) →
      newLens (defaultCpiHandler m1 inv1).2 inv1.infos = newLens (defaultCpiHandler m2 inv2).2 inv2.infos) := by
  intro h
  let i : CpiAccountInfo := ⟨0, inputStart, inputStart + 64, 0, inputStart + 80, inputStart + 32, false, false⟩
  let inv : CpiInvocation := ⟨0x1000, 0, 0, 0, 0, [i], 0, 0⟩
  have hv : cpiView (fun _ => 0) inv = cpiView (fun a => if a = 16 then 1 else 0) inv := by
    have hb : ∀ k ∈ List.range 32, (0x1000 : UInt64) + k.toUInt64 ≠ 16 := by
      intro k hk e
      simp only [List.mem_range] at hk
      have := congrArg UInt64.toNat e
      rw [UInt64.toNat_add] at this; simp at this; omega
    simp only [cpiView, bytesAt, metaView, seedView, inv, Prod.mk.injEq, UInt64.toNat_zero, List.range_zero,
      List.map_nil, and_true]
    exact List.map_congr_left (fun k hk => by simp [hb k hk])
  have hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → (fun _ => (0:UInt8)) a = (fun a => if a = 16 then 1 else 0) a := by
    intro a ha
    have : a ≠ 16 := by intro e; subst e; simp [inputStart] at ha
    simp [this]
  have := h (fun _ => 0) (fun a => if a = 16 then 1 else 0) inv inv hag hv (by
    intro j hj; simp only [inv, List.mem_singleton] at hj; subst hj
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> decide)
  revert this
  simp only [newLens, inv, i, defaultCpiHandler]
  decide

end Sos.Cpi
