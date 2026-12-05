import LeanSVM

/-!
# Stepping through `SolanaM`

The lemmas every proof about a program needs: what a successful `bind`, `require` or `pure` says, and what
lean-svm's raw loads return.
-/

open Lean Elab Tactic Meta in
/-- Unfold the private definitions in the goal (lean-svm keeps some helpers private; a copy of one is shown
equal to it this way). -/
elab "delta_private" : tactic => do
  let g ← getMainGoal
  let t ← g.getType
  let t' ← deltaExpand t (fun n => isPrivateName n)
  replaceMainGoal [← g.replaceTargetDefEq t']

namespace Kit

open LeanSVM

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩
  | err c s1 => rw [hm] at h; cases h

theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  by_cases hc : c = true
  · simp only [hc, ite_true, SolanaM.pure] at h
    cases h; exact ⟨hc, rfl⟩
  · simp only [hc] at h
    cases h

theorem pure_ok {α : Type} {a b : α} {s s' : SvmState} (h : (pure a : SolanaM α) s = .ok b s') : a = b ∧ s' = s := by
  simp only [Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

@[simp] theorem bind_apply {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (s : SvmState) :
    (m >>= f) s = match m s with | .ok a s' => f a s' | .err c s' => .err c s' := rfl

theorem bind_assoc' {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s; simp only [bind_apply]; cases m s <;> rfl

@[simp] theorem pure_apply {α : Type} (a : α) (s : SvmState) : (pure a : SolanaM α) s = .ok a s := rfl

@[simp] theorem require_apply (c : Bool) (e : UInt64) (s : SvmState) :
    SolanaM.require c e s = if c then .ok () s else .err e s := by
  unfold SolanaM.require; cases c <;> rfl

@[simp] theorem rawLoadU8_apply (p : Ptr) (s : SvmState) : rawLoadU8 p s = .ok (s.readU8 p) s := rfl
@[simp] theorem rawLoadU64_apply (p : Ptr) (s : SvmState) : rawLoadU64 p s = .ok (s.readU64 p) s := rfl

/-- A successful load followed by `f` is `f` of the value loaded. -/
theorem load8_ok {β : Type} {p : Ptr} {f : UInt8 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU8 p >>= f) s = .ok b s') : f (s.readU8 p) s = .ok b s' := h
theorem load64_ok {β : Type} {p : Ptr} {f : UInt64 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU64 p >>= f) s = .ok b s') : f (s.readU64 p) s = .ok b s' := h

/-! ## Failing without effect

A step is `Atomic` when, if it fails, it returns the state it was given; it is `ReadOnly` when, if it
succeeds, it does. A sequence of read-only steps ending in any atomic step is atomic: a program built
that way either does all of its writes or none of them. -/

def Atomic {α : Type} (m : SolanaM α) : Prop := ∀ s c s', m s = .err c s' → s' = s
def ReadOnly {α : Type} (m : SolanaM α) : Prop := ∀ s a s', m s = .ok a s' → s' = s

theorem Atomic.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hr : ReadOnly m) (ha : Atomic m) (hf : ∀ a, Atomic (f a)) : Atomic (m >>= f) := by
  intro s c s' h
  simp only [bind_apply] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; rw [hr s a s1 hm] at h; exact hf a _ _ _ h
  | err c1 s1 => rw [hm] at h; cases h; exact ha _ _ _ hm

theorem Atomic.ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α} (hm : Atomic m) (hn : Atomic n) :
    Atomic (if c then m else n) := by
  split <;> assumption

theorem Atomic.of_eq_ok {α : Type} {m : SolanaM α} (h : ∀ s, ∃ a s', m s = .ok a s') : Atomic m := by
  intro s c s' h'; obtain ⟨a, s1, e⟩ := h s; rw [e] at h'; cases h'

theorem atomic_require (c : Bool) (e : UInt64) : Atomic (SolanaM.require c e) := by
  intro s c' s' h; rw [require_apply] at h; split at h <;> cases h; rfl
theorem readOnly_require (c : Bool) (e : UInt64) : ReadOnly (SolanaM.require c e) := by
  intro s a s' h; rw [require_apply] at h; split at h <;> cases h; rfl
theorem atomic_fail {α : Type} (e : UInt64) : Atomic (SolanaM.fail e : SolanaM α) := by
  intro s c s' h; cases h; rfl
theorem atomic_rawLoadU8 (p : Ptr) : Atomic (rawLoadU8 p) := Atomic.of_eq_ok fun _ => ⟨_, _, rfl⟩
theorem readOnly_rawLoadU8 (p : Ptr) : ReadOnly (rawLoadU8 p) := by intro s a s' h; cases h; rfl
theorem atomic_rawLoadU64 (p : Ptr) : Atomic (rawLoadU64 p) := Atomic.of_eq_ok fun _ => ⟨_, _, rfl⟩
theorem readOnly_rawLoadU64 (p : Ptr) : ReadOnly (rawLoadU64 p) := by intro s a s' h; cases h; rfl

/-- Address arithmetic without wrap-around, by `omega` on the numbers the words stand for (kernel-checked,
where `bv_decide` would add a native-code axiom). -/
macro "addr_omega" : tactic => `(tactic| (simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
  UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at * <;> omega))

end Kit
