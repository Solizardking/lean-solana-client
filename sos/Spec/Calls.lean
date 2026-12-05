import Spec.Loops
import Kit.Math

/-!
# Internal calls: the source's stack and the build's frames

A `@[noinline]` helper is compiled as a function of its own, reached by `call`. The build's `call` gives it a
fresh frame (`r10 += 4096`), and it takes its scratch buffers below that frame's top; the Lean source's helper
takes them with `stackAlloc`, below wherever the source's stack pointer has got to. The two sides then keep
their scratch at different addresses. Neither address is ever compared (`Refines` looks at the input region
only), and a helper reads back only what it wrote into its own buffer, so the two runs meet again when the
helper returns: the same value, and memories that differ only below the input region.

The relation is `AgreeFrom lo a b`: the two memories agree at every address from `lo` up. With `lo` the start
of the input region:

* writes of the same value at the same address on both sides keep it (`AgreeFrom.write64`, `.write8`, …);
* a write on one side only, wholly below `lo` (a stack buffer), keeps it (`AgreeFrom.write64_left`, `_right`);
* reads at `lo` or above give the same value (`AgreeFrom.read64`);
* at the end, it is the input-region half of `Refines` (`AgreeFrom.input`).

Values a helper reads back from its own buffer are worked out on each side separately, by
`Kit.readU64_writeU64_same` and `Kit.readU64_writeU64_disjoint` (kernel-checked): on the source side at the
helper's `stackSp`-relative addresses, which `readU64_after_alloc` shows do not depend on where the stack pointer
was, and on the build's side at its frame's `r10`-relative ones.
-/

namespace Spec
open LeanSVM

/-- The two memories agree at every address from `lo` up. -/
def AgreeFrom (lo : UInt64) (a b : SvmState) : Prop := ∀ x : UInt64, lo.toNat ≤ x.toNat → a.mem x = b.mem x

namespace AgreeFrom

theorem refl (lo : UInt64) (a : SvmState) : AgreeFrom lo a a := fun _ _ => rfl

theorem symm {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) : AgreeFrom lo b a := fun x hx => (h x hx).symm

theorem trans {lo : UInt64} {a b c : SvmState} (h1 : AgreeFrom lo a b) (h2 : AgreeFrom lo b c) : AgreeFrom lo a c :=
  fun x hx => (h1 x hx).trans (h2 x hx)

theorem write8 {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) (p : UInt64) (v : UInt8) :
    AgreeFrom lo (a.writeU8 p v) (b.writeU8 p v) := by
  intro x hx; simp only [SvmState.writeU8]; split
  · rfl
  · exact h x hx

theorem write16 {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) (p : UInt64) (v : UInt16) :
    AgreeFrom lo (a.writeU16 p v) (b.writeU16 p v) := (h.write8 _ _).write8 _ _

theorem write32 {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) (p : UInt64) (v : UInt32) :
    AgreeFrom lo (a.writeU32 p v) (b.writeU32 p v) := (h.write16 _ _).write16 _ _

theorem write64 {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) (p v : UInt64) :
    AgreeFrom lo (a.writeU64 p v) (b.writeU64 p v) := (h.write32 _ _).write32 _ _

/-- A word written below `lo`, on one side only. -/
theorem write64_left {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {p : UInt64} (v : UInt64)
    (hp : p.toNat + 8 ≤ lo.toNat) : AgreeFrom lo (a.writeU64 p v) b := by
  intro x hx
  have := lo.toNat_lt
  rw [Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega)]
  exact h x hx

theorem write64_right {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {p : UInt64} (v : UInt64)
    (hp : p.toNat + 8 ≤ lo.toNat) : AgreeFrom lo a (b.writeU64 p v) :=
  (h.symm.write64_left v hp).symm

/-- A word read at `lo` or above. -/
theorem read64 {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {p : UInt64} (hp : lo.toNat ≤ p.toNat)
    (hp' : p.toNat + 8 ≤ 2 ^ 64) : a.readU64 p = b.readU64 p :=
  Kit.readU64_congr fun k hk => h (p + k) (by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [UInt64.toNat_add]; omega)

/-- The input-region half of `Refines`. -/
theorem input {a b : SvmState} (h : AgreeFrom inputStart a b) : ∀ x, x ≥ inputStart → a.mem x = b.mem x :=
  fun x hx => h x (UInt64.le_iff_toNat_le.mp hx)

/-- Changing the source's stack pointer changes no memory. -/
theorem setStackSp {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) (v : UInt64) :
    AgreeFrom lo { a with stackSp := v } b := h

/-- A step that changes no byte outside `[a, b)`, with `b` at or below `lo`, keeps the memory from `lo` up:
the bridge from a helper's frame property (as `Kit.mulDiv64_ok` gives) to `AgreeFrom`. -/
theorem of_frame {lo a b : UInt64} {s s' : SvmState}
    (hfr : ∀ x : UInt64, x.toNat < a.toNat ∨ b.toNat ≤ x.toNat → s'.mem x = s.mem x) (hb : b.toNat ≤ lo.toNat) :
    AgreeFrom lo s' s := fun x hx => hfr x (Or.inr (by omega))

end AgreeFrom

/-- lean-svm's multiply-and-divide in the source: its value does not depend on where the stack pointer is, and the
memory it leaves agrees with the memory before it from the input region up (its 8 bytes of scratch are below
the stack pointer, which is below the input region). A proof about a build that `call`s it pairs this with the
callee's run in its own frame. -/
theorem mulDiv64_agree {a b d q : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (hin : s.stackSp.toNat ≤ inputStart.toNat) (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') :
    q.toNat = a.toNat * b.toNat / d.toNat ∧ AgreeFrom inputStart s' s := by
  obtain ⟨-, hq, -, hm⟩ := Kit.mulDiv64_ok 8 hsp (Nat.le_refl _) h
  refine ⟨hq, AgreeFrom.of_frame (a := s.stackSp - 8) (b := s.stackSp) (fun x hx => hm x ?_) hin⟩
  rcases hx with hx | hx
  · left; exact UInt64.lt_iff_toNat_lt.mpr hx
  · right; exact UInt64.le_iff_toNat_le.mpr hx

/-- On the source side, a buffer `stackAlloc` takes reads back what was written into it, wherever the stack
pointer was: the address is `stackSp - n` on both the write and the read, and the value comes out whatever
`stackSp` is (two words written 8 apart, read back). -/
theorem readU64_after_alloc (s : SvmState) (sp x y : UInt64) :
    ((s.writeU64 (sp - 16) x).writeU64 (sp - 16 + 8) y).readU64 (sp - 16) = x ∧
    ((s.writeU64 (sp - 16) x).writeU64 (sp - 16 + 8) y).readU64 (sp - 16 + 8) = y := by
  refine ⟨?_, Kit.readU64_writeU64_same _ _ _⟩
  generalize sp - 16 = a
  -- the two words are 8 apart, so the second write misses the first whatever the base (mod 2^64)
  have hc := Kit.readU64_congr (s' := (s.writeU64 a x).writeU64 (a + 8) y) (s := s.writeU64 a x) (p := a) (by
    intro k hk
    have hk' := UInt64.lt_iff_toNat_lt.mp hk; simp at hk'
    rw [Kit.mem_writeU64_outside' _ _ _ _ (fun j hj e => by
      have := congrArg UInt64.toNat e
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add] at this; simp at this; omega)])
  rw [hc, Kit.readU64_writeU64_same]

end Spec
