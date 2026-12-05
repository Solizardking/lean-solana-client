import Spec.Calls
import Spec.Insns

/-!
# lean-svm's multiply-and-divide, in any build

lean-svm compiles `LeanSVM.Math.mulDiv64` inline at each use: the fast paths (a zero factor, both factors below
2^32) in the caller, and the slow path as a `call` to `mulDiv128Slow`, itself calling the 64-step long division
`div128Loop`. Both callees are compiled once per build, with their registers fixed (arguments in r1..r5, result
in r0). `DivLoopAt` and `SlowAt` say a build has those instructions at a place; `div_loop` and `slow_call` say
what a call to them does, against Kit's copies of lean-svm's definitions (`Kit.MD.div128Loop`,
`Kit.MD.mulDiv128Slow`, shown equal to lean-svm's private ones by `Kit.MD.slow_eq`). The fast paths are in each
caller, with the caller's registers, and are stepped through there. Seen in build/muldivtest.so (the callee at
73, the loop at 50) and build/lean_amm.so (961 and 938, `Spec.Proofs.lean_amm_mulDiv_at`).
-/

set_option linter.unusedSimpArgs false

namespace Spec
open LeanSVM

/-- The 23 instructions of `div128Loop` at `p`: r1 the remainder, r2 the low word, r3 the quotient so far, r4 the
divisor, r5 the steps left; it returns the quotient in r0, using r6 and r7 as scratch. -/
def DivLoopAt (is : Array Insn) (p : Nat) : Prop :=
  is.getD p .bad = .jmp true 0x50 5 (.imm 0) (p + 3) ∧
  is.getD (p + 1) .bad = .alu true 0xb0 1 (.reg 3) ∧
  is.getD (p + 2) .bad = .ja (p + 21) ∧
  is.getD (p + 3) .bad = .alu true 0xb0 6 (.reg 2) ∧
  is.getD (p + 4) .bad = .alu true 0x70 6 (.imm 0x3f) ∧
  is.getD (p + 5) .bad = .alu true 0xb0 7 (.reg 1) ∧
  is.getD (p + 6) .bad = .alu true 0x70 7 (.imm 0x3f) ∧
  is.getD (p + 7) .bad = .alu true 0x60 1 (.imm 1) ∧
  is.getD (p + 8) .bad = .alu true 0x40 1 (.reg 6) ∧
  is.getD (p + 9) .bad = .alu true 0x60 2 (.imm 1) ∧
  is.getD (p + 10) .bad = .alu true 0x60 3 (.imm 1) ∧
  is.getD (p + 11) .bad = .jmp true 0x50 7 (.imm 0) (p + 17) ∧
  is.getD (p + 12) .bad = .jmp true 0xb0 4 (.reg 1) (p + 17) ∧
  is.getD (p + 13) .bad = .alu true 0xb0 6 (.reg 5) ∧
  is.getD (p + 14) .bad = .alu true 0x0 6 (.imm 0xffffffffffffffff) ∧
  is.getD (p + 15) .bad = .alu true 0xb0 5 (.reg 6) ∧
  is.getD (p + 16) .bad = .ja p ∧
  is.getD (p + 17) .bad = .alu true 0x10 1 (.reg 4) ∧
  is.getD (p + 18) .bad = .alu true 0x40 3 (.imm 1) ∧
  is.getD (p + 19) .bad = .alu true 0x0 5 (.imm 0xffffffffffffffff) ∧
  is.getD (p + 20) .bad = .ja p ∧
  is.getD (p + 21) .bad = .alu true 0xb0 0 (.reg 1) ∧
  is.getD (p + 22) .bad = .exit

/-- The instructions of `mulDiv128Slow` at `q`, calling `div128Loop` at `p`: r1, r2 the factors, r3 the divisor,
r4 where the quotient goes; it returns 0 in r0 having stored the quotient, or the overflow error. -/
def SlowAt (is : Array Insn) (q p : Nat) : Prop :=
  is.getD q .bad = .alu true 0xb0 6 (.reg 3) ∧
  is.getD (q + 1) .bad = .alu true 0xb0 7 (.reg 4) ∧
  is.getD (q + 2) .bad = .alu false 0xb0 5 (.imm 0xffffffffffffffff) ∧
  is.getD (q + 3) .bad = .alu true 0xb0 3 (.reg 1) ∧
  is.getD (q + 4) .bad = .alu true 0x50 3 (.reg 5) ∧
  is.getD (q + 5) .bad = .alu true 0x70 1 (.imm 0x20) ∧
  is.getD (q + 6) .bad = .alu true 0xb0 4 (.reg 2) ∧
  is.getD (q + 7) .bad = .alu true 0x50 4 (.reg 5) ∧
  is.getD (q + 8) .bad = .alu true 0x70 2 (.imm 0x20) ∧
  is.getD (q + 9) .bad = .alu true 0xb0 8 (.reg 3) ∧
  is.getD (q + 10) .bad = .alu true 0x20 8 (.reg 4) ∧
  is.getD (q + 11) .bad = .alu true 0x20 3 (.reg 2) ∧
  is.getD (q + 12) .bad = .alu true 0x20 4 (.reg 1) ∧
  is.getD (q + 13) .bad = .alu true 0x20 1 (.reg 2) ∧
  is.getD (q + 14) .bad = .alu true 0xb0 2 (.reg 8) ∧
  is.getD (q + 15) .bad = .alu true 0x70 2 (.imm 0x20) ∧
  is.getD (q + 16) .bad = .alu true 0xb0 9 (.reg 3) ∧
  is.getD (q + 17) .bad = .alu true 0x50 9 (.reg 5) ∧
  is.getD (q + 18) .bad = .alu true 0x0 2 (.reg 9) ∧
  is.getD (q + 19) .bad = .alu true 0xb0 9 (.reg 4) ∧
  is.getD (q + 20) .bad = .alu true 0x50 9 (.reg 5) ∧
  is.getD (q + 21) .bad = .alu true 0x0 2 (.reg 9) ∧
  is.getD (q + 22) .bad = .alu true 0x50 8 (.reg 5) ∧
  is.getD (q + 23) .bad = .alu true 0xb0 9 (.reg 2) ∧
  is.getD (q + 24) .bad = .alu true 0x60 9 (.imm 0x20) ∧
  is.getD (q + 25) .bad = .alu true 0x40 8 (.reg 9) ∧
  is.getD (q + 26) .bad = .alu true 0x70 3 (.imm 0x20) ∧
  is.getD (q + 27) .bad = .alu true 0x0 1 (.reg 3) ∧
  is.getD (q + 28) .bad = .alu true 0x70 4 (.imm 0x20) ∧
  is.getD (q + 29) .bad = .alu true 0x0 1 (.reg 4) ∧
  is.getD (q + 30) .bad = .alu true 0x70 2 (.imm 0x20) ∧
  is.getD (q + 31) .bad = .alu true 0x0 1 (.reg 2) ∧
  is.getD (q + 32) .bad = .jmp true 0x10 1 (.imm 0) (q + 46) ∧
  is.getD (q + 33) .bad = .jmp true 0xa0 1 (.reg 6) (q + 37) ∧
  is.getD (q + 34) .bad = .lddw 0 0x1800000000 ∧
  is.getD (q + 36) .bad = .exit ∧
  is.getD (q + 37) .bad = .alu true 0xb0 2 (.reg 8) ∧
  is.getD (q + 38) .bad = .alu true 0xb0 3 (.imm 0) ∧
  is.getD (q + 39) .bad = .alu true 0xb0 4 (.reg 6) ∧
  is.getD (q + 40) .bad = .alu true 0xb0 5 (.imm 0x40) ∧
  is.getD (q + 41) .bad = .call p ∧
  is.getD (q + 42) .bad = .alu true 0xb0 1 (.reg 0) ∧
  is.getD (q + 43) .bad = .store 8 7 (.reg 1) 0 ∧
  is.getD (q + 44) .bad = .alu true 0xb0 0 (.imm 0) ∧
  is.getD (q + 45) .bad = .exit ∧
  is.getD (q + 46) .bad = .jmp true 0x10 6 (.imm 0) (q + 49) ∧
  is.getD (q + 47) .bad = .alu true 0x30 8 (.reg 6) ∧
  is.getD (q + 48) .bad = .ja (q + 50) ∧
  is.getD (q + 49) .bad = .alu true 0xb0 8 (.imm 0) ∧
  is.getD (q + 50) .bad = .store 8 7 (.reg 8) 0 ∧
  is.getD (q + 51) .bad = .alu true 0xb0 0 (.imm 0) ∧
  is.getD (q + 52) .bad = .exit

/-- The halves of the 128-bit product, as `mulDiv128Slow` computes them. -/
def mMid (a b : UInt64) : UInt64 :=
  ((a &&& (4294967295 : UInt64)) * (b &&& (4294967295 : UInt64))) >>> (32 : UInt64) +
    ((a &&& (4294967295 : UInt64)) * (b >>> (32 : UInt64)) &&& (4294967295 : UInt64)) +
    ((a >>> (32 : UInt64)) * (b &&& (4294967295 : UInt64)) &&& (4294967295 : UInt64))
def mLo (a b : UInt64) : UInt64 :=
  ((a &&& (4294967295 : UInt64)) * (b &&& (4294967295 : UInt64)) &&& (4294967295 : UInt64)) |||
    (mMid a b <<< (32 : UInt64))
def mHi (a b : UInt64) : UInt64 :=
  (a >>> (32 : UInt64)) * (b >>> (32 : UInt64)) + ((a &&& (4294967295 : UInt64)) * (b >>> (32 : UInt64))) >>> (32 : UInt64) +
    ((a >>> (32 : UInt64)) * (b &&& (4294967295 : UInt64))) >>> (32 : UInt64) + mMid a b >>> (32 : UInt64)

theorem mMid_fold (a b : UInt64) : ((a &&& (4294967295 : UInt64)) * (b &&& (4294967295 : UInt64))) >>> (32 : UInt64) +
    ((a &&& (4294967295 : UInt64)) * (b >>> (32 : UInt64)) &&& (4294967295 : UInt64)) +
    ((a >>> (32 : UInt64)) * (b &&& (4294967295 : UInt64)) &&& (4294967295 : UInt64)) = mMid a b := rfl
theorem mLo_fold (a b : UInt64) :
    ((a &&& (4294967295 : UInt64)) * (b &&& (4294967295 : UInt64)) &&& (4294967295 : UInt64)) |||
    (mMid a b <<< (32 : UInt64)) = mLo a b := rfl
theorem mHi_fold (a b : UInt64) : (a >>> (32 : UInt64)) * (b >>> (32 : UInt64)) +
    ((a &&& (4294967295 : UInt64)) * (b >>> (32 : UInt64))) >>> (32 : UInt64) +
    ((a >>> (32 : UInt64)) * (b &&& (4294967295 : UInt64))) >>> (32 : UInt64) + mMid a b >>> (32 : UInt64) = mHi a b := rfl

/-- Names the register file, so later steps refer to it rather than copy it. -/
theorem regs_gen {is : Array Insn} {m : Mach} {o : Out} (h : Halts is m o) :
    ∃ R, R = m.reg ∧ Halts is { m with reg := R } o := ⟨_, rfl, h⟩

theorem mov32_ones (a : UInt64) : alu32 0xb0 a 0xffffffffffffffff = 4294967295 := by
  simp only [alu32]; rfl

theorem add_neg_one (x : UInt64) : x + 18446744073709551615 = x - 1 := by rw [UInt64.sub_eq_add_neg]; rfl

/-- A call into `div128Loop` (the frame `f` pushed by the call): it returns to `f.ret` with the quotient
`div128Loop r1 r2 r3 r4 r5` in r0, the caller's r6..r10 back, and memory as it was. -/
theorem div_loop {is : Array Insn} {p : Nat} (hl : DivLoopAt is p) (o : Out) :
    ∀ (n : Nat) (reg : Nat → UInt64) (f : Frame) (fs : List Frame) (env : SvmState),
    (reg 5).toNat = n → Halts is ⟨reg, p, f :: fs, env⟩ o →
    ∃ reg' : Nat → UInt64, reg' 0 = Kit.MD.div128Loop (reg 1) (reg 2) (reg 3) (reg 4) (reg 5) ∧
      reg' 6 = f.r6 ∧ reg' 7 = f.r7 ∧ reg' 8 = f.r8 ∧ reg' 9 = f.r9 ∧ reg' 10 = f.r10 ∧
      Halts is ⟨reg', f.ret, fs, env⟩ o := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22⟩ := hl
  intro n
  induction n with
  | zero =>
    intro reg f fs env hr h
    have hz : reg 5 = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    iterate 5 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, jumpTaken, hz, h0, h1, h2, h21, h22,
      Nat.add_assoc] at h)
    refine ⟨_, ?_, by simp [set], by simp [set], by simp [set], by simp [set], by simp [set], h⟩
    rw [Kit.MD.div128Loop]; simp [set, hz]
  | succ n ih =>
    intro reg f fs env hr h
    have hz : reg 5 ≠ 0 := by intro e; rw [e] at hr; simp at hr
    have hn : (reg 5 + 18446744073709551615).toNat = n := by
      rw [UInt64.toNat_add]; have := (reg 5).toNat_lt; simp; omega
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, hz, h0] at h
    iterate 8 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, h3, h4, h5, h6, h7, h8, h9, h10,
      Nat.add_assoc] at h)
    have fin : ∀ reg2 : Nat → UInt64, Halts is ⟨reg2, p, f :: fs, env⟩ o → (reg2 5).toNat = n →
        Kit.MD.div128Loop (reg2 1) (reg2 2) (reg2 3) (reg2 4) (reg2 5) =
          Kit.MD.div128Loop (reg 1) (reg 2) (reg 3) (reg 4) (reg 5) →
        ∃ reg' : Nat → UInt64, reg' 0 = Kit.MD.div128Loop (reg 1) (reg 2) (reg 3) (reg 4) (reg 5) ∧
          reg' 6 = f.r6 ∧ reg' 7 = f.r7 ∧ reg' 8 = f.r8 ∧ reg' 9 = f.r9 ∧ reg' 10 = f.r10 ∧
          Halts is ⟨reg', f.ret, fs, env⟩ o := by
      intro reg2 hh hr2 he
      obtain ⟨reg', e0, e6, e7, e8, e9, e10, hh'⟩ := ih reg2 f fs env hr2 hh
      exact ⟨reg', e0.trans he, e6, e7, e8, e9, e10, hh'⟩
    by_cases hc : reg 1 >>> 63 = 0
    · rw [halts_iff] at h; simp [step, set, Src.get, jumpTaken, hc, h11, Nat.add_assoc] at h
      by_cases hg : reg 4 ≤ (reg 1 <<< 1 ||| reg 2 >>> 63)
      · rw [halts_iff] at h; simp [step, set, Src.get, jumpTaken, hg, h12, Nat.add_assoc] at h
        iterate 4 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, h17, h18, h19, h20, Nat.add_assoc] at h)
        refine fin _ h (by simpa [set] using hn) ?_
        conv => rhs; rw [Kit.MD.div128Loop]
        simp [set, hz, hc, hg, add_neg_one]
      · rw [halts_iff] at h; simp [step, set, Src.get, jumpTaken, hg, h12, Nat.add_assoc] at h
        iterate 4 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, h13, h14, h15, h16, Nat.add_assoc] at h)
        refine fin _ h (by simpa [set] using hn) ?_
        conv => rhs; rw [Kit.MD.div128Loop]
        simp [set, hz, hc, hg, add_neg_one]
    · rw [halts_iff] at h; simp [step, set, Src.get, jumpTaken, hc, h11, Nat.add_assoc] at h
      iterate 4 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, h17, h18, h19, h20, Nat.add_assoc] at h)
      refine fin _ h (by simpa [set] using hn) ?_
      conv => rhs; rw [Kit.MD.div128Loop]
      simp [set, hz, hc, add_neg_one]

/-- What a call returning to the frame `f` leaves: `v` in r0, the caller's r6..r10 back, memory `env`. -/
def Returns (is : Array Insn) (f : Frame) (fs : List Frame) (v : UInt64) (env : SvmState) (o : Out) : Prop :=
  ∃ reg' : Nat → UInt64, reg' 0 = v ∧ reg' 6 = f.r6 ∧ reg' 7 = f.r7 ∧ reg' 8 = f.r8 ∧ reg' 9 = f.r9 ∧
    reg' 10 = f.r10 ∧ Halts is ⟨reg', f.ret, fs, env⟩ o

/-- What a call to lean-svm code returns: 0 and the new memory if the source succeeds, the source's error code
(memory as the source leaves it) if it fails. -/
def Returns.of (is : Array Insn) (f : Frame) (fs : List Frame) (o : Out) : SvmStep Unit → Prop
  | .ok _ env' => Returns is f fs 0 env' o
  | .err e env' => Returns is f fs e env' o

set_option linter.deprecated false in
/-- A call into `mulDiv128Slow` (with room for one more frame) does what lean-svm's source does. -/
theorem slow_call {is : Array Insn} {q p : Nat} (hs : SlowAt is q p) (hl : DivLoopAt is p) {o : Out}
    {reg : Nat → UInt64} {f : Frame} {fs : List Frame} {env : SvmState} (hd : fs.length + 2 < 64)
    (h : Halts is ⟨reg, q, f :: fs, env⟩ o) :
    Returns.of is f fs o (Kit.MD.mulDiv128Slow (reg 1) (reg 2) (reg 3) (reg 4) env) := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23,
    g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g36, g37, g38, g39, g40, g41, g42, g43, g44, g45, g46, g47,
    g48, g49, g50, g51, g52⟩ := hs
  iterate 32 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, mov32_ones, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9,
    g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31,
    Nat.add_assoc] at h)
  obtain ⟨R, hR, h⟩ := regs_gen h
  simp only [Kit.MD.mulDiv128Slow]
  have r1 : R 1 = mHi (reg 1) (reg 2) := by rw [hR]; simp [set, mHi, mMid, UInt64.mul_comm]
  have r8 : R 8 = mLo (reg 1) (reg 2) := by rw [hR]; simp [set, mLo, mMid, UInt64.mul_comm]
  have r6 : R 6 = reg 3 := by rw [hR]; simp [set]
  have r7 : R 7 = reg 4 := by rw [hR]; simp [set]
  have fin : ∀ (pc : Nat) (v : UInt64) (reg' : Nat → UInt64) (env' : SvmState), is.getD pc .bad = .exit →
      Halts is ⟨reg', pc, f :: fs, env'⟩ o → reg' 0 = v → Returns is f fs v env' o := by
    intro pc v reg' env' g h e
    rw [halts_iff] at h; simp [step, g] at h
    exact ⟨_, by simp [set, e], by simp [set], by simp [set], by simp [set], by simp [set], by simp [set], h⟩
  rw [halts_iff] at h; simp [step, Src.get, jumpTaken, g32, r1] at h
  split
  next hz =>
    simp only [beq_iff_eq, mMid_fold, mHi_fold] at hz
    simp only [Returns.of, rawStoreU64, mMid_fold, mLo_fold]; simp only [hz] at h
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, g46, r6] at h
    by_cases h0 : reg 3 = 0
    · simp [h0] at h
      iterate 3 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, store, g49, g50, g51, r7, Nat.add_assoc] at h)
      exact fin _ 0 _ _ g52 (by simpa [h0] using h) (by simp [set])
    · simp [h0] at h
      iterate 4 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, store, h0, g47, g48, g49, g50, g51, r6, r7,
        r8, Nat.add_assoc] at h)
      exact fin _ 0 _ _ g52 h (by simp [set])
  next hz =>
    simp only [beq_iff_eq, mMid_fold, mHi_fold] at hz
    simp [hz] at h
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, g33, r1, r6, Nat.add_assoc] at h
    simp only [SolanaM.require, bind, SolanaM.bind]
    have hd' : ¬ 62 ≤ fs.length := by omega
    by_cases hlt : mHi (reg 1) (reg 2) < reg 3
    · rw [if_pos (by simpa [mHi, mMid] using hlt)]
      simp only [mMid_fold, mHi_fold, mLo_fold]
      simp [hlt] at h
      iterate 5 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, g37, g38, g39, g40, g41, r6, r8, hd',
        Nat.add_assoc] at h)
      obtain ⟨reg', e0, e6, e7, -, -, -, h⟩ := div_loop hl o 64 _ _ _ _ (by simp [set]) h
      simp [set, r1] at e0 e7
      simp only [SolanaM.pure, Returns.of, rawStoreU64]
      iterate 3 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, store, g42, g43, g44, e0, e7, r7,
        Nat.add_assoc] at h)
      exact fin _ 0 _ _ g45 h (by simp [set])
    · rw [if_neg (by simpa [mHi, mMid] using hlt)]
      simp [hlt] at h
      iterate 2 (rw [halts_iff] at h; simp [step, set, g34, g36, Nat.add_assoc] at h)
      simp [SolanaM.fail, Returns.of]
      exact ⟨_, by simp [set], by simp [set], by simp [set], by simp [set], by simp [set], by simp [set], h⟩

end Spec
