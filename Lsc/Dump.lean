import Lean
open Lean IR

namespace Lsc

/-- Run the Lean frontend on `src` and return the IR decls of that module (declaration order). -/
def frontendEnv (src : String) (fileName : String) : IO (Environment × Array Decl) := do
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  -- Linters only produce warnings, which lsc never reads; running them costs ~1 s of
  -- frontend time per build (measured, see docs/SPEED-LEDGER.md). Output IR is unchanged.
  let opts : Options := ({} : Options).setBool `linter.all false
  let some env ← Lean.Elab.runFrontend src opts fileName `LscProg
    | throw <| IO.userError "frontend failed (see errors above)"
  return (env, (getDecls env).reverse.toArray)

def frontendIR (src fileName : String) : IO (Array Decl) := return (← frontendEnv src fileName).2



open Lean IR in
partial def papTargets : FnBody → Array Name
  | .vdecl _ _ (.pap c _) b => (papTargets b).push c
  | .vdecl _ _ _ b => papTargets b
  | .jdecl _ _ v b => papTargets v ++ papTargets b
  | .case _ _ _ alts => alts.foldl (fun acc a => acc ++ papTargets a.body) #[]
  | .ret _ | .jmp .. | .unreachable => #[]
  | b => papTargets b.body

open Lean IR in
def mkBoxed (n : Name) (d : Decl) : Decl := Id.run do
  let ps := d.params
  let isS (t : IRType) := t.isScalar
  let mut next := ps.size + 1
  let bps : Array Param := ps.mapIdx fun i p =>
    { x := ⟨i + 1⟩, borrow := false, ty := if isS p.ty then .object else p.ty }
  let mut binds : Array (VarId × IRType × VarId) := #[]
  let mut args : Array Arg := #[]
  for i in [0:ps.size] do
    if isS ps[i]!.ty then
      binds := binds.push (⟨next⟩, ps[i]!.ty, ⟨i + 1⟩); args := args.push (.var ⟨next⟩); next := next + 1
    else args := args.push (.var ⟨i + 1⟩)
  let r : VarId := ⟨next⟩; let rb : VarId := ⟨next + 1⟩
  let tail : FnBody :=
    if isS d.resultType then
      .vdecl r d.resultType (.fap d.name args) (.vdecl rb .object (.box d.resultType r) (.ret (.var rb)))
    else .vdecl r d.resultType (.fap d.name args) (.ret (.var r))
  let body := binds.foldr (fun (y, t, x) b => .vdecl y t (.unbox x) b) tail
  return .fdecl n bps .object body { maxVar := next + 1, maxJp := 0 }

open Lean IR in
/-- `pap X._boxed` where X is a builtin/extern (e.g. `UInt64.add`): synthesize the boxed
    wrapper from X's IR signature, the same way Lean's ExplicitBoxing does. -/
def addBoxedWrappers (env : Environment) (decls : Array Decl) : Array Decl := Id.run do
  let mut have_ : Std.HashSet Name := decls.foldl (fun s d => s.insert d.name) {}
  let mut out := decls
  for d in decls do
    if let .fdecl _ _ _ b _ := d then
      for c in papTargets b do
        if !have_.contains c then
          if let .str base "_boxed" := c then
            if let some bd := findEnvDecl env base then
              out := out.push (mkBoxed c bd)
              have_ := have_.insert c
  return out

end Lsc
