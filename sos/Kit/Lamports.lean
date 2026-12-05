import Kit.Math
import Kit.Mem

/-!
# Moving lamports without losing any

`moveLamports` takes lamports from one account and gives them to another, with both steps checked. Its
exact meaning is `moveLamports_eq`. When the two balances are separate places in memory (`Apart`: the
8 bytes of one do not overlap the 8 bytes of the other, and neither runs past the end of the address space),
a successful move takes exactly `amt` from the source, gives exactly `amt` to the destination, so leaves
their total as it was, and writes no other byte of memory and nothing else of the state (`moveLamports_ok`).
A failed move names its cause and returns the state it was given (`moveLamports_err`).

Distinct account keys are not enough for `Apart`: the keys are data in the input, the addresses are where
the loader put the accounts. lean-svm's strict parsers (`Input.parseStrictN`) reject duplicate accounts,
and the loader lays non-duplicate accounts out one after another, but that layout is a fact about the
loader, not about `SvmState`, so a program's theorem takes `Apart` as a hypothesis about its two accounts.
-/

namespace Kit

open LeanSVM

/-- An account's balance in state `s`. -/
def bal (s : SvmState) (acc : AccountView) : UInt64 := s.readU64 (acc + ABI.accLamportsOffset)

/-- The 8 bytes at `a` and the 8 bytes at `b` do not overlap, and neither wraps past the end of memory. -/
def Apart (a b : Ptr) : Prop := (a + 8 ≤ b ∨ b + 8 ≤ a) ∧ a ≤ 0xFFFFFFFFFFFFFFF7 ∧ b ≤ 0xFFFFFFFFFFFFFFF7

/-- Address `x` is not one of the 8 bytes at `a`. -/
def Outside (x a : Ptr) : Prop := x < a ∨ a + 8 ≤ x

/-- Take `amt` lamports from `src` (failing with `Err.insufficientFunds` if it holds fewer) and give them to
`dst` (failing with `Err.arithmeticOverflow` if its balance would pass 2^64 - 1). -/
@[inline] def moveLamports (src dst : AccountView) (amt : UInt64) : SolanaM Unit := do
  let sb ← AccountView.lamports src
  let ns ← checkedSub64 sb amt Err.insufficientFunds
  let db ← AccountView.lamports dst
  let nd ← checkedAdd64 db amt
  AccountView.setLamports src ns
  AccountView.setLamports dst nd

theorem moveLamports_eq (src dst : AccountView) (amt : UInt64) (s : SvmState) :
    moveLamports src dst amt s =
      if amt.toNat ≤ (bal s src).toNat then
        if (bal s dst).toNat + amt.toNat < 2 ^ 64 then
          .ok () ((s.writeU64 (src + ABI.accLamportsOffset) (bal s src - amt)).writeU64
            (dst + ABI.accLamportsOffset) (bal s dst + amt))
        else .err Err.arithmeticOverflow s
      else .err Err.insufficientFunds s := by
  unfold moveLamports AccountView.lamports AccountView.setLamports bal
  simp only [bind_apply, rawLoadU64_apply, checkedSub64_eq, checkedAdd64_eq]
  by_cases h1 : amt.toNat ≤ (s.readU64 (src + ABI.accLamportsOffset)).toNat <;>
    by_cases h2 : (s.readU64 (dst + ABI.accLamportsOffset)).toNat + amt.toNat < 2 ^ 64 <;>
    simp [h1, h2, rawStoreU64]

theorem moveLamports_err {src dst : AccountView} {amt c : UInt64} {s s' : SvmState}
    (h : moveLamports src dst amt s = .err c s') :
    s' = s ∧
      ((c = Err.insufficientFunds ∧ (bal s src).toNat < amt.toNat) ∨
       (c = Err.arithmeticOverflow ∧ amt.toNat ≤ (bal s src).toNat ∧
         2 ^ 64 ≤ (bal s dst).toNat + amt.toNat)) := by
  rw [moveLamports_eq] at h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, Or.inr ⟨rfl, by assumption, by omega⟩⟩
  · cases h; exact ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩

theorem moveLamports_ok {src dst : AccountView} {amt : UInt64} {s s' : SvmState} {u : Unit}
    (hap : Apart (src + ABI.accLamportsOffset) (dst + ABI.accLamportsOffset))
    (h : moveLamports src dst amt s = .ok u s') :
    (bal s' src).toNat = (bal s src).toNat - amt.toNat ∧ amt.toNat ≤ (bal s src).toNat ∧
    (bal s' dst).toNat = (bal s dst).toNat + amt.toNat ∧
    (bal s' src).toNat + (bal s' dst).toNat = (bal s src).toNat + (bal s dst).toNat ∧
    (∀ x, Outside x (src + ABI.accLamportsOffset) → Outside x (dst + ABI.accLamportsOffset) →
      s'.mem x = s.mem x) ∧
    { s' with mem := s.mem } = s := by
  obtain ⟨hd, ha, hb⟩ := hap
  rw [moveLamports_eq] at h
  split at h
  · split at h
    · cases h
      rename_i h1 h2
      have hsrc : bal ((s.writeU64 (src + ABI.accLamportsOffset) (bal s src - amt)).writeU64
          (dst + ABI.accLamportsOffset) (bal s dst + amt)) src = bal s src - amt := by
        unfold bal
        rw [Kit.readU64_writeU64_disjoint _ _ _ _ hd.symm hb ha, Kit.readU64_writeU64_same]
      have hdst : bal ((s.writeU64 (src + ABI.accLamportsOffset) (bal s src - amt)).writeU64
          (dst + ABI.accLamportsOffset) (bal s dst + amt)) dst = bal s dst + amt := by
        unfold bal; rw [Kit.readU64_writeU64_same]
      rw [hsrc, hdst, sub_toNat h1, add_toNat h2]
      refine ⟨rfl, h1, rfl, by omega, fun x hx1 hx2 => ?_, rfl⟩
      rw [Kit.mem_writeU64_outside _ _ _ _ hb hx2, Kit.mem_writeU64_outside _ _ _ _ ha hx1]
    · cases h
  · cases h

theorem moveLamports_atomic (src dst : AccountView) (amt : UInt64) : Atomic (moveLamports src dst amt) :=
  fun _ _ _ h => (moveLamports_err h).1

end Kit
