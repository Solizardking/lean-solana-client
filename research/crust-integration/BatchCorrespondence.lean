import BatchSummary
import GeneratedBatchSummary

namespace CrustClientCorrespondence
open CrustClientResearch CrustClientGenerated

theorem remaining_correspondence (expected observed : Nat)
    (he : expected ≤ U64.MAX) (ho : observed ≤ U64.MAX) :
    remaining_records expected observed = some (remainingRecords expected observed) := by
  by_cases h : observed ≤ expected
  · have hle : expected - observed ≤ U64.MAX := by omega
    simp [remaining_records, remainingRecords, he, ho, h, U64.sub, U64.check, hle]
  · simp [remaining_records, remainingRecords, he, ho, h]

theorem complete_correspondence (expected observed : Nat)
    (he : expected ≤ U64.MAX) (ho : observed ≤ U64.MAX) :
    batch_complete expected observed = some (batchComplete expected observed) := by
  simp [batch_complete, batchComplete, he, ho]

theorem count_correspondence (total left right : Nat)
    (ht : total ≤ U64.MAX) (hl : left ≤ U64.MAX) (hr : right ≤ U64.MAX) :
    count_agrees total left right = some (countAgrees total left right) := by
  by_cases h : left ≤ total
  · have hle : total - left ≤ U64.MAX := by omega
    simp [count_agrees, countAgrees, ht, hl, hr, h, U64.sub, U64.check, hle]
  · simp [count_agrees, countAgrees, ht, hl, hr, h]

#print axioms remaining_correspondence
#print axioms complete_correspondence
#print axioms count_correspondence
end CrustClientCorrespondence
