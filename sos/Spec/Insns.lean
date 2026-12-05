import Spec.Sbpf

namespace Spec

/-- An instruction of a program, as decoded. -/
theorem insns_getD (p : Prog) {k : Nat} (hk : k < p.code.size) : p.insns.getD k .bad = decode p.code k := by
  simp [Prog.insns, Array.getD, hk]

end Spec
