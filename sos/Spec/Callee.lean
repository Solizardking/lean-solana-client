import Spec.MulDiv

/-!
# Functions of a build, one at a time

`CallDoes is c d P Q`: the function of the build `is` at `c`, called from any frame with `d` more frames free,
in registers and memory satisfying `P`, returns (to its caller, r6..r10 restored) a value and memory satisfying
`Q`. `call_step` uses such a fact at a `call`: a run through a caller then never enters the callee's code.
-/

namespace Spec
open LeanSVM

def CallDoes (is : Array Insn) (c d : Nat) (P : (Nat → UInt64) → SvmState → Prop)
    (Q : (Nat → UInt64) → SvmState → UInt64 → SvmState → Prop) : Prop :=
  ∀ (reg : Nat → UInt64) (f : Frame) (fs : List Frame) (env : SvmState) (o : Out),
    fs.length + d < 64 → P reg env → Halts is ⟨reg, c, f :: fs, env⟩ o →
    ∃ v env', Q reg env v env' ∧ Returns is f fs v env' o

/-- A `call` to a function known by `CallDoes`: the run goes on after the call, with the callee's value in r0,
r6..r10 as they were, and the callee's memory. -/
theorem call_step {is : Array Insn} {pc c d : Nat} {P Q} (hc : is.getD pc .bad = .call c) (hC : CallDoes is c d P Q)
    {reg : Nat → UInt64} {fs : List Frame} {env : SvmState} {o : Out} (hd : fs.length + 1 + d < 64)
    (hP : P (set reg 10 (reg 10 + 4096)) env) (h : Halts is ⟨reg, pc, fs, env⟩ o) :
    ∃ v env' reg', Q (set reg 10 (reg 10 + 4096)) env v env' ∧ reg' 0 = v ∧ reg' 6 = reg 6 ∧ reg' 7 = reg 7 ∧
      reg' 8 = reg 8 ∧ reg' 9 = reg 9 ∧ reg' 10 = reg 10 ∧ Halts is ⟨reg', pc + 1, fs, env'⟩ o := by
  rw [halts_iff] at h
  have : ¬ fs.length + 1 ≥ 64 := by omega
  simp only [step, hc, this, ↓reduceIte] at h
  obtain ⟨v, env', hQ, reg', e0, e6, e7, e8, e9, e10, h'⟩ := hC _ _ fs env o (by omega) hP h
  exact ⟨v, env', reg', hQ, e0, e6, e7, e8, e9, e10, h'⟩

/-- A function's `exit`: it returns r0 to its caller. -/
theorem exit_returns {is : Array Insn} {pc : Nat} (hx : is.getD pc .bad = .exit) {reg : Nat → UInt64} {f : Frame}
    {fs : List Frame} {env : SvmState} {o : Out} (h : Halts is ⟨reg, pc, f :: fs, env⟩ o) :
    Returns is f fs (reg 0) env o := by
  rw [halts_iff] at h; simp only [step, hx] at h
  exact ⟨_, by simp [set], by simp [set], by simp [set], by simp [set], by simp [set], by simp [set], h⟩

theorem Returns.congr_v {is : Array Insn} {f : Frame} {fs : List Frame} {v w : UInt64} {env : SvmState} {o : Out}
    (e : v = w) (h : Returns is f fs w env o) : Returns is f fs v env o := e ▸ h

end Spec
