import Lean
open Lean IR

namespace Lsc

/-- Run the Lean frontend on `src` and return the IR decls of that module (declaration order). -/
def frontendEnv (src : String) (fileName : String) : IO (Environment × Array Decl) := do
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let opts : Options := ({} : Options)
  let some env ← Lean.Elab.runFrontend src opts fileName `LscProg
    | throw <| IO.userError "frontend failed (see errors above)"
  return (env, (getDecls env).reverse.toArray)

def frontendIR (src fileName : String) : IO (Array Decl) := return (← frontendEnv src fileName).2

end Lsc
