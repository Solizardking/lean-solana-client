import Spec.Sbpf

/-!
# What it means for a build to do what its Lean source says

`Refines p src`: whenever the program `p` (a build's instruction words), started on any memory, finishes, the
Lean source `src` run on the same memory exits with the same code and leaves every byte of the input region
(from 0x400000000: the accounts the runtime takes back) as the program left it. The calls to other programs
are answered by the memory's own `cpiHandler` on both sides, so it holds whatever those programs do.
-/

namespace Spec

open LeanSVM

def inputStart : UInt64 := 0x400000000

/-- The program's constants are where it reads them (address 0), and the source's stack starts where the
program's first frame does (lean-svm's default, 0x200001000: its stack buffers then lie where the build's do). -/
def Loaded (p : Prog) (env : SvmState) : Prop :=
  (∀ i < p.ro.size, env.mem i.toUInt64 = p.ro.get! i) ∧ env.stackSp = 0x200001000

def Refines (p : Prog) (src : Ptr → SolanaM Unit) : Prop :=
  ∀ (env env' : SvmState) (fuel : Nat) (r0 : UInt64), Loaded p env →
    run p fuel (start p env) = some (.exit r0 env') →
    (SolanaM.runEntry (src inputStart) env).1 = r0 ∧
    ∀ a, a ≥ inputStart → (SolanaM.runEntry (src inputStart) env).2.mem a = env'.mem a

end Spec
