import Poc.Airdrop
/-
# AirdropInvariants — implicit invariants of `Poc.Airdrop`, proved or refuted

Companion to `proofs/INVARIANT-LEDGER.md`. This module has no namespace;
its definitions live at the root. The file's own checks are runtime
PASS/FAIL lines; here the accounting identity is proved for all lists,
the Merkle promotion rule and singleton behaviour are proved, and the
headline counterexample shows the Merkle commitment does **not** bind
the full amount: amounts are truncated to 8 little-endian bytes in the
leaf, so amounts differing by `256^8 = 2^64` collide exactly.
-/

namespace AirdropInvariants

/-! ## PROVED: accounting -/

/-- The foldl accumulator form of the total: folding from `acc` yields
    `acc + Σ amounts`. -/
theorem foldl_total (rs : List Recipient) (acc : Nat) :
    rs.foldl (fun a r => a + r.amount) acc
      = acc + (rs.map (·.amount)).sum := by
  induction rs generalizing acc with
  | nil => simp
  | cons r rs ih => simp [ih]; omega

/-- **Accounting identity, for every list**: the computed total is
    exactly the sum of the amounts — no recipient is dropped, doubled,
    or re-weighted by the fold. (The source checks this only on its
    one example list, as a runtime test.) -/
theorem totalAmount_eq_sum (rs : List Recipient) :
    totalAmount rs = (rs.map (·.amount)).sum := by
  show rs.foldl (fun a r => a + r.amount) 0 = _
  rw [foldl_total]; simp

/-- The total splits over concatenation of recipient lists. -/
theorem totalAmount_append (rs ss : List Recipient) :
    totalAmount (rs ++ ss) = totalAmount rs + totalAmount ss := by
  rw [totalAmount_eq_sum, totalAmount_eq_sum, totalAmount_eq_sum,
    List.map_append, List.sum_append]

/-! ## PROVED: Merkle structure -/

/-- One pairing pass never grows the level. -/
theorem pairUp_length_le : ∀ l : List ByteArray, (pairUp l).length ≤ l.length := by
  intro l
  induction l using pairUp.induct with
  | case1 => simp [pairUp]
  | case2 x => simp [pairUp]
  | case3 x y rest ih => simp only [pairUp, List.length_cons]; omega

/-- The odd-leaf rule, exactly as documented: a lone odd leaf is
    *promoted unchanged*, not duplicated-and-hashed. -/
theorem pairUp_odd_promoted (a b c : ByteArray) :
    pairUp [a, b, c] = [sha256 (a ++ b), c] := rfl

/-- A singleton list's root is its leaf hash. -/
theorem merkleRoot_singleton (r : Recipient) :
    merkleRoot [r] = leafHash r := by
  simp [merkleRoot, leavesOf, rootGo]

/-- A singleton list's inclusion proof is empty (the leaf is promoted
    all the way to the root). -/
theorem inclusionProof_singleton (r : Recipient) :
    inclusionProof [r] 0 = [] := by
  simp [inclusionProof, leavesOf, proofGo]

/-- …and that empty proof verifies against the singleton root. -/
theorem verifyProof_singleton (r : Recipient) :
    verifyProof (leafHash r) (inclusionProof [r] 0) (merkleRoot [r]) = true := by
  simp [inclusionProof, leavesOf, proofGo, merkleRoot, rootGo, verifyProof, bytesEq]

/-- The amount encoding is always exactly 8 bytes. -/
theorem amountLE8_size (n : Nat) : (amountLE8 n).size = 8 := by
  show ((List.range 8).map fun i => ((n / 256 ^ i) % 256).toUInt8).toArray.size = 8
  rw [List.size_toArray, List.length_map, List.length_range]

/-! ## COUNTEREXAMPLE: the commitment does not bind amounts ≥ 2^64 -/

/-- The 8-byte little-endian encoding truncates: `0` and `256^8 = 2^64`
    encode to the identical byte string. Kernel-checked by `decide`
    on the encoding function alone (no SHA-256 evaluation needed). -/
theorem amountLE8_truncates : amountLE8 0 = amountLE8 (256 ^ 8) := by decide

/-- Therefore two recipients at the same address whose amounts differ
    by `2^64` have the *identical leaf hash*: the Merkle leaf commits
    only to `amount mod 2^64`. -/
theorem counterexample_leaf_collision :
    leafHash ⟨"11111111111111111111111111111111", 0⟩
      = leafHash ⟨"11111111111111111111111111111111", 256 ^ 8⟩ := by
  have h : amountLE8 0 = amountLE8 (256 ^ 8) := amountLE8_truncates
  simp only [leafHash, h]

/-- …and therefore the identical Merkle root, while the two lists'
    totals differ by `2^64`. An operator anchoring this root has *not*
    committed to which of the two distributions it is. (In practice
    amounts are token base units and `2^64` exceeds any real supply —
    but nothing in `validList` or the leaf rule states or checks that
    bound; see the next item.) -/
theorem counterexample_root_collision_total_differs :
    merkleRoot [⟨"11111111111111111111111111111111", 0⟩]
      = merkleRoot [⟨"11111111111111111111111111111111", 256 ^ 8⟩]
    ∧ totalAmount [⟨"11111111111111111111111111111111", 256 ^ 8⟩]
      = 256 ^ 8 := by
  refine ⟨?_, by decide⟩
  rw [merkleRoot_singleton, merkleRoot_singleton]
  exact counterexample_leaf_collision

/-- **FALSE: "`validList` ensures the amounts are the amounts
    committed."** A list whose sole amount is `2^64` passes the
    validator (`amount > 0`, no duplicates) even though its leaf
    commits to amount `0` (by the collision above): the validator
    checks no upper bound against the 8-byte encoding. -/
theorem counterexample_validList_accepts_truncated_amount :
    validList [⟨"x", 256 ^ 8⟩] = true := by decide

end AirdropInvariants
