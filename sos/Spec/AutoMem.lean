import Spec.Lemmas
import Kit.Mem

/-!
# Memories compared from the input region up

A build and its source may keep scratch at different stack addresses (an internal call's frame against the
source's `stackAlloc`); `Refines` compares the input region only. `Agree a b`: the memories agree from the
input region up. The `agree_*` lemmas peel writes off two memories: a write below the input region on either
side, or the same write on both. `r64_w64_*`: a word read back from where it was written, or from elsewhere.
-/

namespace Spec
open LeanSVM

def Agree (a b : UInt64 → UInt8) : Prop := ∀ x : UInt64, 17179869184 ≤ x → a x = b x

theorem agree_refl (m : UInt64 → UInt8) : Agree m m := fun _ _ => rfl

theorem ne_of_below {a x : UInt64} {n : Nat} (ha : a.toNat + n ≤ 17179869184) (hx : 17179869184 ≤ x) :
    ∀ k : UInt64, k.toNat < n → x ≠ a + k := by
  intro k hk e; subst e
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add] at hx
  have := k.toNat_lt; have := a.toNat_lt; simp at *; omega

theorem agree_w8_l {m n : UInt64 → UInt8} {a : UInt64} {v : UInt8} (ha : a.toNat + 1 ≤ 17179869184)
    (h : Agree m n) : Agree (M.w8 m a v) n := fun x hx => by
  have := ne_of_below ha hx 0 (by decide); rw [UInt64.add_zero] at this
  simp [M.w8, this, h x hx]

theorem agree_w16_l {m n : UInt64 → UInt8} {a : UInt64} {v : UInt16} (ha : a.toNat + 2 ≤ 17179869184)
    (h : Agree m n) : Agree (M.w16 m a v) n := fun x hx => by
  have h' := ne_of_below ha hx
  have h0 := h' 0 (by decide); have h1 := h' 1 (by decide); rw [UInt64.add_zero] at h0
  simp [M.w16, M.w8, h0, h1, h x hx]

theorem agree_w32_l {m n : UInt64 → UInt8} {a : UInt64} {v : UInt32} (ha : a.toNat + 4 ≤ 17179869184)
    (h : Agree m n) : Agree (M.w32 m a v) n := fun x hx => by
  have h' := ne_of_below ha hx
  have h0 := h' 0 (by decide); have h1 := h' 1 (by decide); have h2 := h' 2 (by decide); have h3 := h' 3 (by decide)
  rw [UInt64.add_zero] at h0
  simp [M.w32, M.w16, M.w8, h0, h1, h2, h3, UInt64.add_assoc, h x hx]

theorem agree_w64_l {m n : UInt64 → UInt8} {a v : UInt64} (ha : a.toNat + 8 ≤ 17179869184)
    (h : Agree m n) : Agree (M.w64 m a v) n := fun x hx => by
  have h' := ne_of_below ha hx
  have h0 := h' 0 (by decide); have h1 := h' 1 (by decide); have h2 := h' 2 (by decide); have h3 := h' 3 (by decide)
  have h4 := h' 4 (by decide); have h5 := h' 5 (by decide); have h6 := h' 6 (by decide); have h7 := h' 7 (by decide)
  rw [UInt64.add_zero] at h0
  simp [M.w64, M.w32, M.w16, M.w8, h0, h1, h2, h3, h4, h5, h6, h7, UInt64.add_assoc, h x hx]

theorem Agree.symm {a b : UInt64 → UInt8} (h : Agree a b) : Agree b a := fun x hx => (h x hx).symm

theorem agree_w8_r {m n : UInt64 → UInt8} {a : UInt64} {v : UInt8} (ha : a.toNat + 1 ≤ 17179869184)
    (h : Agree m n) : Agree m (M.w8 n a v) := (agree_w8_l ha h.symm).symm
theorem agree_w16_r {m n : UInt64 → UInt8} {a : UInt64} {v : UInt16} (ha : a.toNat + 2 ≤ 17179869184)
    (h : Agree m n) : Agree m (M.w16 n a v) := (agree_w16_l ha h.symm).symm
theorem agree_w32_r {m n : UInt64 → UInt8} {a : UInt64} {v : UInt32} (ha : a.toNat + 4 ≤ 17179869184)
    (h : Agree m n) : Agree m (M.w32 n a v) := (agree_w32_l ha h.symm).symm
theorem agree_w64_r {m n : UInt64 → UInt8} {a v : UInt64} (ha : a.toNat + 8 ≤ 17179869184)
    (h : Agree m n) : Agree m (M.w64 n a v) := (agree_w64_l ha h.symm).symm

theorem agree_w8 {m n : UInt64 → UInt8} {a a' : UInt64} {v v' : UInt8} (ha : a = a') (hv : v = v')
    (h : Agree m n) : Agree (M.w8 m a v) (M.w8 n a' v') := fun x hx => by
  subst ha hv; simp only [M.w8]; split
  · rfl
  · exact h x hx

theorem agree_w16 {m n : UInt64 → UInt8} {a a' : UInt64} {v v' : UInt16} (ha : a = a') (hv : v = v')
    (h : Agree m n) : Agree (M.w16 m a v) (M.w16 n a' v') :=
  agree_w8 (by rw [ha]) (by rw [hv]) (agree_w8 ha (by rw [hv]) h)

theorem agree_w32 {m n : UInt64 → UInt8} {a a' : UInt64} {v v' : UInt32} (ha : a = a') (hv : v = v')
    (h : Agree m n) : Agree (M.w32 m a v) (M.w32 n a' v') :=
  agree_w16 (by rw [ha]) (by rw [hv]) (agree_w16 ha (by rw [hv]) h)

theorem agree_w64 {m n : UInt64 → UInt8} {a a' v v' : UInt64} (ha : a = a') (hv : v = v')
    (h : Agree m n) : Agree (M.w64 m a v) (M.w64 n a' v') :=
  agree_w32 (by rw [ha]) (by rw [hv]) (agree_w32 ha (by rw [hv]) h)

theorem agree_wbytes {m n : UInt64 → UInt8} {a a' : UInt64} {bs bs' : List UInt8} (ha : a = a') (hb : bs = bs')
    (h : Agree m n) : Agree (M.wbytes m a bs) (M.wbytes n a' bs') := by
  subst ha hb
  induction bs generalizing m n a with
  | nil => exact h
  | cons b bs ih => exact ih (agree_w8 rfl rfl h)

theorem r64_w64_same (m : UInt64 → UInt8) (p v : UInt64) : M.r64 (M.w64 m p v) p = v :=
  Kit.readU64_writeU64_same ({ mem := m } : SvmState) p v

theorem r64_w64_disjoint (m : UInt64 → UInt8) (p q v : UInt64) (h : p + 8 ≤ q ∨ q + 8 ≤ p)
    (hp : p ≤ 0xFFFFFFFFFFFFFFF7) (hq : q ≤ 0xFFFFFFFFFFFFFFF7) : M.r64 (M.w64 m p v) q = M.r64 m q :=
  Kit.readU64_writeU64_disjoint ({ mem := m } : SvmState) p q v h hp hq

/-- The input region of two memories, write by write: scratch below it on either side dropped, the same write on
both sides peeled (its address and value left as goals). -/
macro "agree_tac" : tactic => `(tactic| (
  show Agree _ _
  repeat' (first
    | with_reducible exact agree_refl _
    | apply agree_w64_l (by decide) | apply agree_w64_r (by decide)
    | apply agree_w32_l (by decide) | apply agree_w32_r (by decide)
    | apply agree_w16_l (by decide) | apply agree_w16_r (by decide)
    | apply agree_w8_l (by decide) | apply agree_w8_r (by decide)
    | apply agree_w64 | apply agree_w32 | apply agree_w16 | apply agree_w8 | apply agree_wbytes
    | with_reducible rfl)))

end Spec
