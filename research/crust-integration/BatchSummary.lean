import Std

-- Separate Nat model; the domain restriction to u64 is documented rather
-- than asserted as an equivalence theorem about emitted native code.
namespace CrustClientResearch

def remainingRecords (expected observed : Nat) : Nat :=
  if observed ≤ expected then expected - observed else 0

def batchComplete (expected observed : Nat) : Bool :=
  decide (expected = observed)

def countAgrees (total left right : Nat) : Bool :=
  decide (left ≤ total) && decide (right = total - left)

theorem remaining_eq_sub (expected observed : Nat) :
    remainingRecords expected observed = expected - observed := by
  unfold remainingRecords
  split <;> omega

theorem complete_iff (expected observed : Nat) :
    batchComplete expected observed = true ↔ expected = observed := by
  simp [batchComplete]

theorem counts_iff (total left right : Nat) :
    countAgrees total left right = true ↔ left + right = total := by
  simp [countAgrees, Bool.and_eq_true]
  omega

end CrustClientResearch
