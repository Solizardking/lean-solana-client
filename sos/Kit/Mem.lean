import Kit.Step

/-!
# Memory, kernel-checked

lean-svm's lemmas about reading and writing words (`SvmState.readU64_writeU64_same`, `…_disjoint`,
`mem_writeU64_outside`) are proven with `bv_decide`, which adds an axiom for each native-code check. These are
the same facts proven by the kernel alone: a word is read as the sum of its bytes times powers of 256, a
written word's bytes are its base-256 digits, and `omega` does the rest. Kit and the reference programs use
these, so their theorems rest on Lean's three standard axioms only.
-/

namespace Kit

open LeanSVM

private theorem or_shift32 (x y k : UInt32) (hk : k.toNat < 32) (hx : x.toNat < 2 ^ k.toNat)
    (hy : y.toNat * 2 ^ k.toNat < 2 ^ 32) : (x ||| y <<< k).toNat = x.toNat + y.toNat * 2 ^ k.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hy,
    Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]

private theorem or_shift64 (x y k : UInt64) (hk : k.toNat < 64) (hx : x.toNat < 2 ^ k.toNat)
    (hy : y.toNat * 2 ^ k.toNat < 2 ^ 64) : (x ||| y <<< k).toNat = x.toNat + y.toNat * 2 ^ k.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hy,
    Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]

theorem readU32_toNat (s : SvmState) (a : UInt64) :
    (s.readU32 a).toNat = (s.mem a).toNat + (s.mem (a + 1)).toNat * 2 ^ 8 + (s.mem (a + 2)).toNat * 2 ^ 16 +
      (s.mem (a + 3)).toNat * 2 ^ 24 := by
  unfold SvmState.readU32
  have b0 := (s.mem a).toNat_lt; have b1 := (s.mem (a + 1)).toNat_lt
  have b2 := (s.mem (a + 2)).toNat_lt; have b3 := (s.mem (a + 3)).toNat_lt
  have h1 := or_shift32 (s.mem a).toUInt32 (s.mem (a + 1)).toUInt32 8 (by decide)
    (by simp [UInt8.toNat_toUInt32]; omega) (by simp [UInt8.toNat_toUInt32]; omega)
  have h2 := or_shift32 _ (s.mem (a + 2)).toUInt32 16 (by decide)
    (by rw [h1]; simp [UInt8.toNat_toUInt32]; omega) (by simp [UInt8.toNat_toUInt32]; omega)
  have h3 := or_shift32 _ (s.mem (a + 3)).toUInt32 24 (by decide)
    (by rw [h2, h1]; simp [UInt8.toNat_toUInt32]; omega) (by simp [UInt8.toNat_toUInt32]; omega)
  simp only [h3, h2, h1, UInt8.toNat_toUInt32]; rfl

theorem readU64_toNat (s : SvmState) (a : UInt64) :
    (s.readU64 a).toNat = (s.readU32 a).toNat + (s.readU32 (a + 4)).toNat * 2 ^ 32 := by
  unfold SvmState.readU64
  have b0 := (s.readU32 a).toNat_lt; have b1 := (s.readU32 (a + 4)).toNat_lt
  rw [or_shift64 _ _ 32 (by decide) (by simp [UInt32.toNat_toUInt64]; omega)
    (by simp [UInt32.toNat_toUInt64]; omega)]
  simp [UInt32.toNat_toUInt64]

/-- A word reads the same in two states that agree on its 8 bytes. -/
theorem readU64_congr {s s' : SvmState} {p : Ptr} (h : ∀ k : UInt64, k < 8 → s'.mem (p + k) = s.mem (p + k)) :
    s'.readU64 p = s.readU64 p := by
  unfold SvmState.readU64 SvmState.readU32
  have e0 := h 0 (by decide); rw [UInt64.add_zero] at e0
  have e1 := h 1 (by decide); have e2 := h 2 (by decide); have e3 := h 3 (by decide)
  have e4 := h 4 (by decide); have e5 := h 5 (by decide); have e6 := h 6 (by decide)
  have e7 := h 7 (by decide)
  simp only [UInt64.add_assoc, UInt64.reduceAdd, e0, e1, e2, e3, e4, e5, e6, e7]

theorem mem_writeU64_outside (s : SvmState) (a x v : UInt64) (ha : a ≤ 0xFFFFFFFFFFFFFFF7)
    (hout : x < a ∨ a + 8 ≤ x) : (s.writeU64 a v).mem x = s.mem x := by
  have ne : ∀ k : UInt64, k < 8 → x ≠ a + k := fun k hk he => by
    subst he; addr_omega
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  have n0 : x ≠ a := by have := ne 0 (by decide); rwa [UInt64.add_zero] at this
  simp [n0, ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 4 (by decide), ne 5 (by decide),
    ne 6 (by decide), ne 7 (by decide)]

/-- The same, for any `x` none of the 8 bytes from `a` is (counting modulo 2^64). -/
theorem mem_writeU64_outside' (s : SvmState) (a x v : UInt64) (ne : ∀ k : UInt64, k.toNat < 8 → x ≠ a + k) :
    (s.writeU64 a v).mem x = s.mem x := by
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  have n0 : x ≠ a := by have := ne 0 (by decide); rwa [UInt64.add_zero] at this
  simp [n0, ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 4 (by decide), ne 5 (by decide),
    ne 6 (by decide), ne 7 (by decide)]

theorem readU64_writeU64_disjoint (s : SvmState) (a b v : UInt64) (h : a + 8 ≤ b ∨ b + 8 ≤ a)
    (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hb : b ≤ 0xFFFFFFFFFFFFFFF7) : (s.writeU64 a v).readU64 b = s.readU64 b :=
  readU64_congr fun k hk => mem_writeU64_outside s a (b + k) v ha (by addr_omega)

theorem readU64_writeU64_same (s : SvmState) (a v : UInt64) : (s.writeU64 a v).readU64 a = v := by
  apply UInt64.toNat_inj.mp
  rw [readU64_toNat, readU32_toNat, readU32_toNat]
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  simp [UInt64.toNat_shiftRight, UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8,
    UInt32.toNat_shiftRight, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have := v.toNat_lt
  omega

@[simp] theorem mem_writeU8_self (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).mem a = v := by
  simp [SvmState.writeU8]

theorem mem_writeU8_ne (s : SvmState) (a x : UInt64) (v : UInt8) (h : x ≠ a) : (s.writeU8 a v).mem x = s.mem x := by
  simp [SvmState.writeU8, h]

theorem readU64_writeU8_outside (s : SvmState) (a b : UInt64) (v : UInt8) (h : a < b ∨ b + 8 ≤ a)
    (hb : b ≤ 0xFFFFFFFFFFFFFFF7) : (s.writeU8 a v).readU64 b = s.readU64 b :=
  readU64_congr fun k hk => mem_writeU8_ne s a (b + k) v (fun he => by subst he; addr_omega)

theorem mem_writeU32_outside (s : SvmState) (a x : UInt64) (v : UInt32) (ha : a ≤ 0xFFFFFFFFFFFFFFFB)
    (hout : x < a ∨ a + 4 ≤ x) : (s.writeU32 a v).mem x = s.mem x := by
  have ne : ∀ k : UInt64, k < 4 → x ≠ a + k := fun k hk he => by
    subst he; addr_omega
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  have n0 : x ≠ a := by have := ne 0 (by decide); rwa [UInt64.add_zero] at this
  simp [n0, ne 1 (by decide), ne 2 (by decide), ne 3 (by decide)]

theorem readU64_writeU32_outside (s : SvmState) (a b : UInt64) (v : UInt32) (h : a + 4 ≤ b ∨ b + 8 ≤ a)
    (ha : a ≤ 0xFFFFFFFFFFFFFFFB) (hb : b ≤ 0xFFFFFFFFFFFFFFF7) : (s.writeU32 a v).readU64 b = s.readU64 b :=
  readU64_congr fun k hk => mem_writeU32_outside s a (b + k) v ha (by addr_omega)

/-- The bytes of a written 32-bit word, low first. -/
theorem mem_writeU32_bytes (s : SvmState) (a : UInt64) (v : UInt32) :
    (s.writeU32 a v).mem a = v.toUInt8 ∧ (s.writeU32 a v).mem (a + 1) = (v >>> 8).toUInt8 ∧
    (s.writeU32 a v).mem (a + 2) = (v >>> 16).toUInt8 ∧ (s.writeU32 a v).mem (a + 3) = (v >>> 24).toUInt8 := by
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;>
    (apply UInt8.toNat_inj.mp; simp [UInt32.toNat_toUInt16, UInt16.toNat_toUInt8, UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega)

@[simp] theorem cpiHandler_writeU64 (s : SvmState) (a v : UInt64) : (s.writeU64 a v).cpiHandler = s.cpiHandler := rfl
@[simp] theorem cpiHandler_writeU32 (s : SvmState) (a : UInt64) (v : UInt32) :
    (s.writeU32 a v).cpiHandler = s.cpiHandler := rfl
@[simp] theorem cpiHandler_writeU8 (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).cpiHandler = s.cpiHandler := rfl

@[simp] theorem stackSp_writeU64 (s : SvmState) (a v : UInt64) : (s.writeU64 a v).stackSp = s.stackSp := rfl
@[simp] theorem stackSp_writeU32 (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).stackSp = s.stackSp := rfl
@[simp] theorem stackSp_writeU8 (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).stackSp = s.stackSp := rfl

end Kit
