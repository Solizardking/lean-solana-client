import Spec.Halts

/-!
# Tactics for symbolic runs

`gen_env h`: in `h : Halts is ⟨reg, pc, frames, env⟩ o`, replace `env` (unless it is already a variable) by a
fresh variable `e`, keeping `he : env = e`. A long run then never carries its whole memory: each step works on a
small term, and the equations rebuild it once, where the run ends (`subst_vars`).
-/

namespace Spec

open Lean Meta Elab Tactic

elab "gen_env " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars decl.type
  -- Halts is m o
  guard (ty.isAppOfArity ``Spec.Halts 3)
  let m := ty.getArg! 1
  guard (m.isAppOfArity ``Spec.Mach.mk 4)
  let env := m.getArg! 3
  if env.isFVar then return
  let g ← getMainGoal
  let (_, _, g') ← g.generalizeHyp #[{ expr := env, xName? := `e, hName? := `he }] #[decl.fvarId]
  replaceMainGoal [g']

end Spec
