/-
  Effect-safety checker for lsc intrinsics.

  Model: every effectful intrinsic takes a sequencing token and returns a value that must be
  threaded (by data dependency) into the next effect and finally into the function's result.
  If that invariant holds on every control path, Lean's optimizer cannot drop (DCE), merge (CSE),
  hoist (closed-term extraction — additionally blocked by @[never_extract]) or reorder effects.

  We check it twice:
   * on the *initial* LCNF (`LCNF.toDecl`, before any optimization) — catches source bugs such as
     `let _ := writeStr ..` or two effects consuming the same token;
   * on the final `Lean.IR` that lsc actually compiles — catches anything the optimizer did.

  `dep(x)` = sequence number of the newest effect `x` depends on. An effect is OK iff the max dep
  of its args equals the latest effect on this path. Data flow is transparent through builtins,
  library functions, projections, ctors and `LSC.after`; it is *cut* (dep 0) by calls to pure
  user functions, since the optimizer may inline them and drop an ignored token.
-/
import Lean
open Lean

namespace Lsc.Effects

def effectIntrinsics : List String :=
  ["syscall6", "load8", "load16", "load32", "load64", "store8", "store16", "store32", "store64",
   "xadd64", "xchg64", "cas64", "mfence", "pause", "rdtsc", "futexWait", "futexWake", "writeStr", "bytesPtr", "bytesAlloc",
   "vload", "vload128", "vstore", "vstore128", "vbcast32", "vadd32", "vadd64", "vxor", "vand", "vor", "vandn",
   "vshufb", "vadd32m", "vsrl32", "vsll32", "vsrl64", "vsll64",
   "vaesenc", "vaesenclast", "vaesencm", "vaesenclastm", "vxor128m", "vclmul",
   "cpuidA", "cpuidB", "cpuidC", "cpuidD", "xgetbv",
   "vadd32x", "vadd32xm", "vshufbx", "vsrl32x", "vsll32x", "vshufd", "vpalignr", "vunpacklo64", "vunpackhi64",
   "vaesenc256", "vaesenclast256", "vaesenc256m", "vaesenclast256m", "vclmul256",
   "vload512", "vstore512", "vbcast32z", "vbcast64z", "vadd32z", "vadd64z", "vsub64z",
   "vxorz", "vandz", "vorz", "vandnz", "vshufbz", "vpermq",
   "vsrl32z", "vsll32z", "vsrl64z", "vsll64z", "vmadd52lo", "vmadd52hi",
   "vaesencz", "vaesenclastz", "vclmulz",
   "sha256rnds2", "sha256rnds2m", "sha256msg1", "sha256msg2", "sha256msg2m"]

def isEffectIntrinsic : Name → Bool
  | .str (.str .anonymous "LSC") s => effectIntrinsics.contains s
  | _ => false

def normName (n : Name) : Name :=
  match n with
  | .str p "_unsafe_rec" => p
  | _ => n

/-- user functions that (transitively) perform effects, from final IR -/
partial def effectfulFns (decls : Array IR.Decl) : Std.HashSet Name := Id.run do
  let m : Std.HashMap Name IR.Decl := decls.foldl (fun m d => m.insert d.name d) {}
  let rec calls : IR.FnBody → Array Name
    | .vdecl _ _ (.fap c _) b => (calls b).push c
    | .vdecl _ _ (.pap c _) b => (calls b).push c
    | .vdecl _ _ _ b => calls b
    | .jdecl _ _ v b => calls v ++ calls b
    | .case _ _ _ alts => alts.foldl (fun acc a => acc ++ calls a.body) #[]
    | .ret _ | .jmp .. | .unreachable => #[]
    | b => calls b.body
  let callMap : Std.HashMap Name (Array Name) := decls.foldl (fun mp d =>
    match d with | .fdecl f _ _ b _ => mp.insert f (calls b) | _ => mp) {}
  let mut eff : Std.HashSet Name := {}
  let mut changed := true
  while changed do
    changed := false
    for (f, cs) in callMap.toList do
      if !eff.contains f && cs.any (fun c => isEffectIntrinsic c || eff.contains c) then
        eff := eff.insert f; changed := true
  let _ := m
  return eff

structure G where
  next : Nat := 1
  errors : Array String := #[]
  jpUsedOuter : Std.HashSet Nat := {}
  jpCarry : Std.HashSet Nat := {}

structure St (K : Type) [BEq K] [Hashable K] where
  deps : Std.HashMap K Nat := {}
  last : Nat := 0
  /-- newest effect that the current control path depends on (case discriminants) -/
  ctl : Nat := 0
  /-- inside a join point body before its first effect: (jp key, jp base seq, param pseudo-seq) -/
  jpCtx : Option (Nat × Nat × Nat) := none
  jps : Std.HashMap K (Nat × Nat × Nat) := {}   -- jp → (key, base, P)

abbrev EM := StateM G

def err (fn : Name) (msg : String) : EM Unit :=
  modify fun g => { g with errors := g.errors.push s!"{fn}: {msg}" }

def fresh : EM Nat := modifyGet fun g => (g.next, { g with next := g.next + 1 })

/-- is token dependency `d` acceptable as "depends on the latest effect"? -/
def tokOk [BEq K] [Hashable K] (st : St K) (d0 : Nat) : EM Bool := do
  let d := max d0 st.ctl
  if d == st.last then
    if let some (key, base, _) := st.jpCtx then
      if d == base then modify fun g => { g with jpUsedOuter := g.jpUsedOuter.insert key }
    return true
  match st.jpCtx with
  | some (_, _, p) => return d == p
  | none => return false

def afterEffect [BEq K] [Hashable K] (st : St K) (x : K) (s : Nat) : St K :=
  { st with deps := st.deps.insert x s, last := s, jpCtx := none }

/-! ### Initial LCNF -/
section LCNF
open Lean.Compiler.LCNF

def argDep (st : St FVarId) : Arg .pure → Nat
  | .fvar f => st.deps.getD f 0
  | _ => 0

partial def checkCode (eff user : Std.HashSet Name) (fn : Name) (st : St FVarId) : Code .pure → EM Unit
  | .let d k => do
      let maxA (as : Array (Arg .pure)) := as.foldl (fun m a => max m (argDep st a)) 0
      match d.value with
      | .const c _ as =>
        let c := normName c
        if isEffectIntrinsic c || eff.contains c then
          let dA := maxA as
          unless ← tokOk st dA do
            err fn s!"effect `{c}` (bound to `{d.binderName}`) does not consume the latest effect's result — it could be dropped or reordered"
          let s ← fresh
          checkCode eff user fn (afterEffect st d.fvarId s) k
        else
          let dv := if user.contains c then 0 else maxA as   -- pure user fn cuts dependency
          checkCode eff user fn { st with deps := st.deps.insert d.fvarId dv } k
      | .fvar f as =>
        checkCode eff user fn { st with deps := st.deps.insert d.fvarId (max (st.deps.getD f 0) (maxA as)) } k
      | .proj _ _ s =>
        checkCode eff user fn { st with deps := st.deps.insert d.fvarId (st.deps.getD s 0) } k
      | _ => checkCode eff user fn st k
  | .fun d k => do
      checkCode eff user fn {} d.value     -- local lambda: its own chain
      checkCode eff user fn st k
  | .jp d k => do
      let key ← fresh
      let p ← fresh
      let st' := { st with jps := st.jps.insert d.fvarId (key, st.last, p) }
      let bodySt : St FVarId := { st' with
        deps := d.params.foldl (fun m q => m.insert q.fvarId p) st'.deps, jpCtx := some (key, st.last, p) }
      checkCode eff user fn bodySt d.value
      checkCode eff user fn st' k
  | .jmp j as => do
      let some (key, base, _) := st.jps.get? j | return
      if st.last != base then
        let dA := as.foldl (fun m a => max m (argDep st a)) 0
        unless ← tokOk st dA do err fn "jump to join point drops the effect chain"
        modify fun g => { g with jpCarry := g.jpCarry.insert key }
  | .cases c => do
      let dd := st.deps.getD c.discr 0
      for a in c.alts do
        match a with
        | .alt _ ps code => checkCode eff user fn { st with deps := ps.foldl (fun m q => m.insert q.fvarId dd) st.deps, ctl := max st.ctl dd } code
        | .default code => checkCode eff user fn { st with ctl := max st.ctl dd } code
        | _ => pure ()
  | .return x => do
      unless ← tokOk st (st.deps.getD x 0) do
        err fn s!"result does not depend on the last effect — that effect's result is unused (it may be dropped or reordered)"
  | _ => pure ()

end LCNF

/-! ### Final IR -/
section IRcheck
open Lean.IR

def irArgDep (st : St Nat) : Arg → Nat
  | .var v => st.deps.getD v.idx 0
  | .erased => 0

partial def checkIR (eff : Std.HashSet Name) (userFns : Std.HashSet Name) (fn : Name) (st : St Nat) : FnBody → EM Unit
  | .vdecl x _ e b => do
      let maxA (ys : Array Arg) := ys.foldl (fun m a => max m (irArgDep st a)) 0
      let vd (v : VarId) := st.deps.getD v.idx 0
      match e with
      | .fap c ys =>
        if isEffectIntrinsic c || eff.contains c then
          unless ← tokOk st (maxA ys) do
            err fn s!"[IR] effect `{c}` (x_{x.idx}) does not consume the latest effect's result"
          let s ← fresh
          checkIR eff userFns fn (afterEffect st x.idx s) b
        else
          let d := if userFns.contains c then 0 else maxA ys   -- pure user fn cuts dependency
          checkIR eff userFns fn { st with deps := st.deps.insert x.idx d } b
      | .ctor _ ys | .reuse _ _ _ ys | .pap _ ys => checkIR eff userFns fn { st with deps := st.deps.insert x.idx (maxA ys) } b
      | .ap f ys => checkIR eff userFns fn { st with deps := st.deps.insert x.idx (max (vd f) (maxA ys)) } b
      | .proj _ y | .uproj _ y | .sproj _ _ y | .box _ y | .unbox y | .reset _ y | .isShared y =>
        checkIR eff userFns fn { st with deps := st.deps.insert x.idx (vd y) } b
      | .lit _ => checkIR eff userFns fn st b
  | .jdecl j xs v b => do
      let key ← fresh
      let p ← fresh
      let st' := { st with jps := st.jps.insert j.idx (key, st.last, p) }
      let bodySt : St Nat := { st' with
        deps := xs.foldl (fun m q => m.insert q.x.idx p) st'.deps, jpCtx := some (key, st.last, p) }
      checkIR eff userFns fn bodySt v
      checkIR eff userFns fn st' b
  | .jmp j ys => do
      let some (key, base, _) := st.jps.get? j.idx | return
      if st.last != base then
        let dA := ys.foldl (fun m a => max m (irArgDep st a)) 0
        unless ← tokOk st dA do err fn "[IR] jump to join point drops the effect chain"
        modify fun g => { g with jpCarry := g.jpCarry.insert key }
  | .case _ x _ alts => do
      let dd := st.deps.getD x.idx 0
      for a in alts do checkIR eff userFns fn { st with ctl := max st.ctl dd } a.body
  | .ret a => do
      unless ← tokOk st (irArgDep st a) do
        err fn s!"[IR] result does not depend on the last effect"
  | .unreachable => pure ()
  | b => checkIR eff userFns fn st b.body

end IRcheck

def finish (g : G) : Array String :=
  if g.jpCarry.toList.any (fun k => g.jpUsedOuter.contains k) then
    g.errors.push "join point ignores the effect chain carried by its parameters"
  else g.errors

/-- Check the final IR of all reachable user functions. -/
def checkIRDecls (decls : Array IR.Decl) (reachable : Array Name) : Array String :=
  let eff := effectfulFns decls
  let user : Std.HashSet Name := decls.foldl (fun s d => match d with | .fdecl f .. => s.insert f | _ => s) {}
  let m : Std.HashMap Name IR.Decl := decls.foldl (fun m d => m.insert d.name d) {}
  let act : EM Unit := do
    for n in reachable do
      if let some (.fdecl f xs _ b _) := m.get? n then
        let st : St Nat := { deps := xs.foldl (fun mp p => mp.insert p.x.idx 0) {} }
        checkIR eff user f st b
  finish (act.run {}).2

/-- Check the initial (pre-optimization) LCNF of the given source declarations. -/
def checkLCNF (env : Environment) (decls : Array IR.Decl) (names : Array Name) : IO (Array String) := do
  let eff := effectfulFns decls
  let user : Std.HashSet Name := decls.foldl (fun s d => match d with | .fdecl f .. => s.insert f | _ => s) {}
  let ctx : Core.Context := { fileName := "<lsc>", fileMap := default, options := {} }
  let x : CoreM (Array String) := do
    let mut g : G := {}
    for n in names do
      try
        let d ← (Compiler.LCNF.toDecl n).run (phase := .base)
        if let .code c := d.value then
          let ((), g') := (checkCode eff user n {} c).run g
          g := g'
      catch _ => pure ()
    return finish g
  let (r, _) ← x.toIO ctx { env := env }
  return r

end Lsc.Effects
