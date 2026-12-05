import Spec.Lemmas

/-!
# lean-svm's account walk, in any build

lean-svm compiles `skipAccounts` to one loop of 13 instructions, whatever registers and place it is given
(N counts down, C is the cursor, T a scratch register). `skip_loop`: wherever a build has that loop, running it
ends where `skipAccounts` does. A proof about a build needs only the 13 instructions, checked by evaluation.
-/

set_option linter.unusedSimpArgs false

namespace Spec
open LeanSVM

/-- A step, anywhere but at `stop` (so that a symbolic run halts there). -/
theorem halts_step {is : Array Insn} {m : Mach} {o : Out} (stop : Nat) (_ : m.pc ≠ stop) :
    Halts is m o ↔ match step is m with | .running m' => Halts is m' o | o' => o' = o := halts_iff

/-- The loop at `pc`, leaving to `exit`. -/
def SkipLoopAt (is : Array Insn) (pc exit N T C : Nat) : Prop :=
  is.getD pc .bad = .jmp true 0x10 N (.imm 0) exit ∧
  is.getD (pc + 1) .bad = .load 1 T C 0 ∧
  is.getD (pc + 2) .bad = .jmp true 0x10 T (.imm 0xff) (pc + 6) ∧
  is.getD (pc + 3) .bad = .alu true 0xb0 T (.reg C) ∧
  is.getD (pc + 4) .bad = .alu true 0x0 T (.imm 8) ∧
  is.getD (pc + 5) .bad = .ja (pc + 10) ∧
  is.getD (pc + 6) .bad = .load 8 T C 0x50 ∧
  is.getD (pc + 7) .bad = .alu true 0x0 T (.imm 0x2867) ∧
  is.getD (pc + 8) .bad = .alu true 0x50 T (.imm 0xfffffffffffffff8) ∧
  is.getD (pc + 9) .bad = .alu true 0x0 T (.reg C) ∧
  is.getD (pc + 10) .bad = .alu true 0x0 N (.imm 0xffffffffffffffff) ∧
  is.getD (pc + 11) .bad = .alu true 0xb0 C (.reg T) ∧
  is.getD (pc + 12) .bad = .ja pc

theorem skip_loop {is : Array Insn} {pc exit N T C : Nat} (hl : SkipLoopAt is pc exit N T C)
    (hNT : N ≠ T) (hNC : N ≠ C) (hTC : T ≠ C) (o : Out) :
    ∀ (n : Nat) (reg : Nat → UInt64) (frames : List Frame) (env : SvmState),
    (reg N).toNat = n → Halts is ⟨reg, pc, frames, env⟩ o →
    ∃ reg', reg' C = skipV env (reg C) n ∧ (∀ i, i ≠ N → i ≠ T → i ≠ C → reg' i = reg i) ∧
      Halts is ⟨reg', exit, frames, env⟩ o := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hl
  have hTN := hNT.symm; have hCN := hNC.symm; have hCT := hTC.symm
  intro n
  induction n with
  | zero =>
    intro reg frames env hr h
    have hz : reg N = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    rw [halts_iff] at h
    simp [step, h0, Src.get, jumpTaken, hz] at h
    exact ⟨reg, rfl, fun _ _ _ _ => rfl, h⟩
  | succ n ih =>
    intro reg frames env hr h
    have hz : reg N ≠ 0 := by intro e; rw [e] at hr; simp at hr
    have hdup := u8_toUInt64_eq (env.readU8 (reg C)) 255 (by decide)
    have hn : (reg N + 18446744073709551615).toNat = n := by
      rw [UInt64.toNat_add]; have := (reg N).toNat_lt; simp; omega
    by_cases hd : env.readU8 (reg C) = 0xFF
    · have hd' : (env.readU8 (reg C)).toUInt64 = 255 := hdup.mpr hd
      iterate 10 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', h0, h1, h2, h3,
        h4, h5, h6, h7, h8, h9, h10, h11, h12, hNT, hNC, hTC, hTN, hCN, hCT, Nat.add_assoc] at h)
      obtain ⟨reg', hc, hp, hh⟩ := ih _ frames env (by simpa [set, hNT, hNC] using hn) h
      refine ⟨reg', ?_, ?_, hh⟩
      · rw [hc]; simp [set, skipV, nextAcc, hd, hCN, hCT]
      · intro i a b c; rw [hp i a b c]; simp [set, a, b, c]
    · have hd' : (env.readU8 (reg C)).toUInt64 ≠ 255 := fun e => hd (hdup.mp e)
      iterate 9 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', h0, h1, h2, h3,
        h4, h5, h6, h7, h8, h9, h10, h11, h12, hNT, hNC, hTC, hTN, hCN, hCT, Nat.add_assoc] at h)
      obtain ⟨reg', hc, hp, hh⟩ := ih _ frames env (by simpa [set, hNT, hNC] using hn) h
      refine ⟨reg', ?_, ?_, hh⟩
      · rw [hc]; simp [set, skipV, nextAcc, hd, hCN, hCT]
      · intro i a b c; rw [hp i a b c]; simp [set, a, b, c]

end Spec
