import Kit.Step

/-!
# Account checks

The checks a Solana program makes of the accounts it is given, each with its exact meaning: a check
succeeds exactly when the condition holds of the input, and then changes nothing. Each `_eq` theorem is the
whole behaviour of the check; the `_ok` corollaries are the form a proof about a program uses.
-/

namespace Kit

open LeanSVM

/-- The 32-byte key at `p`, as four words. -/
def key (s : SvmState) (p : Ptr) : UInt64 × UInt64 × UInt64 × UInt64 :=
  (s.readU64 p, s.readU64 (p + 8), s.readU64 (p + 16), s.readU64 (p + 24))

/-- lean-svm's key comparison is equality of the two keys. -/
theorem pubkeyEq_eq (p q : Ptr) (s : SvmState) :
    pubkeyEq p q s = .ok (decide (key s p = key s q)) s := by
  unfold pubkeyEq key
  simp only [bind_apply, rawLoadU64_apply]
  by_cases h0 : s.readU64 p = s.readU64 q <;> simp [h0]
  by_cases h1 : s.readU64 (p + 8) = s.readU64 (q + 8) <;> simp [h1]
  by_cases h2 : s.readU64 (p + 16) = s.readU64 (q + 16) <;> simp [h2]
  by_cases h3 : s.readU64 (p + 24) = s.readU64 (q + 24) <;> simp [h3]

/-- Succeeds exactly when the account signed. -/
@[inline] def requireSigner (acc : AccountView) (err : UInt64 := Err.missingRequiredSignature) : SolanaM Unit := do
  SolanaM.require (← acc.isSigner) err

/-- Succeeds exactly when the account was passed writable. -/
@[inline] def requireWritable (acc : AccountView) (err : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  SolanaM.require (← acc.isWritable) err

/-- Succeeds exactly when the account's address is the key at `k`. -/
@[inline] def requireKey (acc : AccountView) (k : Ptr) (err : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq acc.keyPtr k) err

/-- Succeeds exactly when the account's owner is the key at `k` (for example the program's own id). -/
@[inline] def requireOwner (acc : AccountView) (k : Ptr) (err : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq acc.ownerPtr k) err

/-- Succeeds exactly when the two accounts have different addresses. -/
@[inline] def requireDistinct (a b : AccountView) (err : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  SolanaM.require (!(← pubkeyEq a.keyPtr b.keyPtr)) err

theorem requireSigner_eq (acc : AccountView) (err : UInt64) (s : SvmState) :
    requireSigner acc err s = if s.readU8 (acc + 1) ≠ 0 then .ok () s else .err err s := by
  unfold requireSigner AccountView.isSigner
  simp only [bind_apply, rawLoadU8_apply, pure_apply, require_apply, ABI.accIsSignerOffset]
  by_cases h : s.readU8 (acc + 1) = 0 <;> simp [h]

theorem requireWritable_eq (acc : AccountView) (err : UInt64) (s : SvmState) :
    requireWritable acc err s = if s.readU8 (acc + 2) ≠ 0 then .ok () s else .err err s := by
  unfold requireWritable AccountView.isWritable
  simp only [bind_apply, rawLoadU8_apply, pure_apply, require_apply, ABI.accIsWritableOffset]
  by_cases h : s.readU8 (acc + 2) = 0 <;> simp [h]

theorem requireKey_eq (acc : AccountView) (k : Ptr) (err : UInt64) (s : SvmState) :
    requireKey acc k err s = if key s (acc + 8) = key s k then .ok () s else .err err s := by
  unfold requireKey AccountView.keyPtr
  simp only [bind_apply, pubkeyEq_eq, require_apply, ABI.accKeyOffset]
  by_cases h : key s (acc + 8) = key s k <;> simp [h]

theorem requireOwner_eq (acc : AccountView) (k : Ptr) (err : UInt64) (s : SvmState) :
    requireOwner acc k err s = if key s (acc + 40) = key s k then .ok () s else .err err s := by
  unfold requireOwner AccountView.ownerPtr
  simp only [bind_apply, pubkeyEq_eq, require_apply, ABI.accOwnerOffset]
  by_cases h : key s (acc + 40) = key s k <;> simp [h]

theorem requireDistinct_eq (a b : AccountView) (err : UInt64) (s : SvmState) :
    requireDistinct a b err s = if key s (a + 8) ≠ key s (b + 8) then .ok () s else .err err s := by
  unfold requireDistinct AccountView.keyPtr
  simp only [bind_apply, pubkeyEq_eq, require_apply, ABI.accKeyOffset]
  by_cases h : key s (a + 8) = key s (b + 8) <;> simp [h]

theorem requireSigner_ok {acc : AccountView} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireSigner acc err s = .ok u s') : s.readU8 (acc + 1) ≠ 0 ∧ s' = s := by
  rw [requireSigner_eq] at h; split at h <;> cases h; exact ⟨by assumption, rfl⟩

theorem requireWritable_ok {acc : AccountView} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireWritable acc err s = .ok u s') : s.readU8 (acc + 2) ≠ 0 ∧ s' = s := by
  rw [requireWritable_eq] at h; split at h <;> cases h; exact ⟨by assumption, rfl⟩

theorem requireKey_ok {acc : AccountView} {k : Ptr} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireKey acc k err s = .ok u s') : key s (acc + 8) = key s k ∧ s' = s := by
  rw [requireKey_eq] at h; split at h <;> cases h; exact ⟨by assumption, rfl⟩

theorem requireOwner_ok {acc : AccountView} {k : Ptr} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireOwner acc k err s = .ok u s') : key s (acc + 40) = key s k ∧ s' = s := by
  rw [requireOwner_eq] at h; split at h <;> cases h; exact ⟨by assumption, rfl⟩

theorem requireDistinct_ok {a b : AccountView} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireDistinct a b err s = .ok u s') : key s (a + 8) ≠ key s (b + 8) ∧ s' = s := by
  rw [requireDistinct_eq] at h; split at h <;> cases h; exact ⟨by assumption, rfl⟩

theorem requireSigner_atomic (acc : AccountView) (err : UInt64) : Atomic (requireSigner acc err) := by
  intro s c s' h; rw [requireSigner_eq] at h; split at h <;> cases h; rfl
theorem requireWritable_atomic (acc : AccountView) (err : UInt64) : Atomic (requireWritable acc err) := by
  intro s c s' h; rw [requireWritable_eq] at h; split at h <;> cases h; rfl
theorem requireKey_atomic (acc : AccountView) (k : Ptr) (err : UInt64) : Atomic (requireKey acc k err) := by
  intro s c s' h; rw [requireKey_eq] at h; split at h <;> cases h; rfl
theorem requireOwner_atomic (acc : AccountView) (k : Ptr) (err : UInt64) : Atomic (requireOwner acc k err) := by
  intro s c s' h; rw [requireOwner_eq] at h; split at h <;> cases h; rfl
theorem requireDistinct_atomic (a b : AccountView) (err : UInt64) : Atomic (requireDistinct a b err) := by
  intro s c s' h; rw [requireDistinct_eq] at h; split at h <;> cases h; rfl

theorem requireSigner_readOnly (acc : AccountView) (err : UInt64) : ReadOnly (requireSigner acc err) :=
  fun _ _ _ h => (requireSigner_ok h).2
theorem requireWritable_readOnly (acc : AccountView) (err : UInt64) : ReadOnly (requireWritable acc err) :=
  fun _ _ _ h => (requireWritable_ok h).2
theorem requireKey_readOnly (acc : AccountView) (k : Ptr) (err : UInt64) : ReadOnly (requireKey acc k err) :=
  fun _ _ _ h => (requireKey_ok h).2
theorem requireOwner_readOnly (acc : AccountView) (k : Ptr) (err : UInt64) : ReadOnly (requireOwner acc k err) :=
  fun _ _ _ h => (requireOwner_ok h).2
theorem requireDistinct_readOnly (a b : AccountView) (err : UInt64) : ReadOnly (requireDistinct a b err) :=
  fun _ _ _ h => (requireDistinct_ok h).2

end Kit
