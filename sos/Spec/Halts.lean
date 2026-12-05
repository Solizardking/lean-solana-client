import Spec.Refine

/-!
# Runs that finish, without counting steps

`Halts is m o`: from `m`, the decoded program `is` reaches the end `o`. A proof that a build refines its
source steps through it symbolically (`halts_iff`) and handles a loop by induction on the run.
-/

namespace Spec

open LeanSVM

inductive Halts (is : Array Insn) : Mach → Out → Prop
  | next {m m' o} : step is m = .running m' → Halts is m' o → Halts is m o
  | stop {m o} : step is m = o → (∀ m', o ≠ .running m') → Halts is m o

theorem runI_halts {is : Array Insn} : ∀ {fuel m o}, runI is fuel m = some o → Halts is m o
  | 0, _, _, h => by simp [runI] at h
  | fuel + 1, m, o, h => by
    unfold runI at h
    cases hs : step is m with
    | running m' => rw [hs] at h; exact .next hs (runI_halts h)
    | exit r e => rw [hs] at h; cases h; exact .stop hs (by intro _ h; cases h)
    | fault pc => rw [hs] at h; cases h; exact .stop hs (by intro _ h; cases h)

theorem halts_iff {is : Array Insn} {m : Mach} {o : Out} :
    Halts is m o ↔ match step is m with | .running m' => Halts is m' o | o' => o' = o := by
  constructor
  · intro h
    cases h with
    | next hs h' => rw [hs]; exact h'
    | stop hs hn =>
      cases hm : step is m with
      | running m' => rw [hm] at hs; exact absurd hs.symm (hn m')
      | exit r e => simp only; rw [← hs, hm]
      | fault pc => simp only; rw [← hs, hm]
  · intro h
    cases hm : step is m with
    | running m' => rw [hm] at h; exact .next hm h
    | exit r e => rw [hm] at h; exact .stop (by rw [hm]; exact h) (by intro _ h'; rw [← h] at h'; cases h')
    | fault pc => rw [hm] at h; exact .stop (by rw [hm]; exact h) (by intro _ h'; rw [← h] at h'; cases h')

/-- `Refines`, from a proof about finished runs. -/
theorem refines_of_halts {p : Prog} {src : Ptr → SolanaM Unit}
    (h : ∀ env env' r0, Loaded p env → Halts p.insns (start p env) (.exit r0 env') →
      (SolanaM.runEntry (src inputStart) env).1 = r0 ∧
      ∀ a, a ≥ inputStart → (SolanaM.runEntry (src inputStart) env).2.mem a = env'.mem a) : Refines p src :=
  fun env env' _ r0 hl hr => h env env' r0 hl (runI_halts hr)

end Spec
