import Spec.Halts

/-!
# Refinement on the inputs of one instruction

`RefinesOn P p src`: `Refines p src`, for the memories satisfying `P` only (the AMM's build against its source,
one instruction at a time).
-/

namespace Spec
open LeanSVM

def RefinesOn (P : SvmState → Prop) (p : Prog) (src : Ptr → SolanaM Unit) : Prop :=
  ∀ (env env' : SvmState) (fuel : Nat) (r0 : UInt64), Loaded p env → P env →
    run p fuel (start p env) = some (.exit r0 env') →
    (SolanaM.runEntry (src inputStart) env).1 = r0 ∧
    ∀ a, a ≥ inputStart → (SolanaM.runEntry (src inputStart) env).2.mem a = env'.mem a

theorem refinesOn_of_halts {P : SvmState → Prop} {p : Prog} {src : Ptr → SolanaM Unit}
    (h : ∀ env env' r0, Loaded p env → P env → Halts p.insns (start p env) (.exit r0 env') →
      (SolanaM.runEntry (src inputStart) env).1 = r0 ∧
      ∀ a, a ≥ inputStart → (SolanaM.runEntry (src inputStart) env).2.mem a = env'.mem a) :
    RefinesOn P p src :=
  fun env env' _ r0 hl hp hr => h env env' r0 hl hp (runI_halts hr)

end Spec
