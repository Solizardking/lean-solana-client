/-
  Linear-scan register allocation over Lean IR.

  Positions are assigned in exactly the order `Codegen.emitBody` emits code. In lsc's code layout
  every jump is forward (case alts, join points are placed after their users) except the
  self-tail-call back-edge to the function entry. Because IR vars are single-assignment (join point
  params are assigned at their `jmp` sites), the interval [first def/use, last use] is a sound live
  range; parameters are kept live for the whole function when there is a back-edge.
-/
import Lean
open Lean IR

namespace Lsc.RA

/-- Allocatable registers: callee-saved in lsc's private ABI. rax/rcx/rdx/r11 stay scratch. -/
def allocatable : Array Nat := #[3, 12, 13, 14, 15, 6, 7, 8, 9, 10]   -- rbx r12-r15 rsi rdi r8-r10

def isScalar : IRType → Bool
  | .uint8 | .uint16 | .uint32 | .uint64 | .usize => true
  | _ => false

/-- SSA def scan: literal scalars and `UInt64.add b k` address forms. -/
partial def scanDefs (b0 : FnBody) : Std.HashMap Nat Nat × Std.HashMap Nat (VarId × Nat) := Id.run do
  let mut cs : Std.HashMap Nat Nat := {}
  let mut ads : Std.HashMap Nat (VarId × Nat) := {}
  let mut stack : Array FnBody := #[b0]
  while h : stack.size > 0 do
    let b := stack[stack.size - 1]
    stack := stack.pop
    match b with
    | .vdecl x ty (.lit (.num n)) k =>
      if n < 2^31 && isScalar ty then cs := cs.insert x.idx n
      stack := stack.push k
    | .vdecl x _ (.fap c #[.var bv, .var kv]) k =>
      if c == ``UInt64.add then
        if let some n := cs.get? kv.idx then ads := ads.insert x.idx (bv, n)
      stack := stack.push k
    | .vdecl _ _ _ k => stack := stack.push k
    | .jdecl _ _ v k => stack := (stack.push v).push k
    | .case _ _ _ alts => for a in alts do stack := stack.push a.body
    | .ret _ | .jmp .. | .unreachable => pure ()
    | b => stack := stack.push b.body
  return (cs, ads)


def isMemIntrinsic (c : Name) : Bool :=
  match c with
  | .str (.str .anonymous "LSC") s => s.startsWith "load" || s.startsWith "store"
  | _ => false

structure LState where
  pos : Nat := 1
  first : Std.HashMap Nat Nat := {}
  last : Std.HashMap Nat Nat := {}
  jps : Std.HashMap Nat (Array Param) := {}
  backEdge : Bool := false
  addrs : Std.HashMap Nat (VarId × Nat) := {}

abbrev LM := StateM LState

def touch (v : Nat) : LM Unit := modify fun s =>
  { s with first := if s.first.contains v then s.first else s.first.insert v s.pos,
           last := s.last.insert v s.pos }
def tick : LM Unit := modify fun s => { s with pos := s.pos + 1 }
def argT : Arg → LM Unit | .var v => touch v.idx | .erased => pure ()

def exprUses : IR.Expr → LM Unit
  | .fap c ys => do
      ys.forM argT
      -- a folded address `[b + k]` reads b at the load/store, so b must stay live until here
      if isMemIntrinsic c then
        if let some (Arg.var a) := (ys[0]? : Option Arg) then
          if let some (b, _) := (← get).addrs.get? a.idx then touch b.idx
  | .pap _ ys | .ctor _ ys | .reuse _ _ _ ys => ys.forM argT
  | .ap x ys => do touch x.idx; ys.forM argT
  | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x => touch x.idx
  | .reset _ _ | .isShared _ | .lit _ => pure ()

partial def walk (self : Name) (nparams : Nat) : FnBody → LM Unit
  | .vdecl x _ (.fap c ys) (.ret (.var r)) =>
    if c == self && r == x && ys.size == nparams then do
      ys.forM argT; tick; modify fun s => { s with backEdge := true }
    else do exprUses (.fap c ys); touch x.idx; tick
  | .vdecl x _ e b => do exprUses e; touch x.idx; tick; walk self nparams b
  | .jdecl j xs v b => do
      modify fun s => { s with jps := s.jps.insert j.idx xs }
      walk self nparams b; walk self nparams v
  | .jmp j ys => do
      ys.forM argT
      if let some xs := (← get).jps.get? j.idx then xs.forM (touch ·.x.idx)
      tick
  | .set x _ y b => do touch x.idx; argT y; tick; walk self nparams b
  | .uset x _ y b | .sset x _ _ y _ b => do touch x.idx; touch y.idx; tick; walk self nparams b
  | .setTag x _ b => do touch x.idx; tick; walk self nparams b
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => walk self nparams b
  | .ret a => do argT a; tick
  | .unreachable => tick
  | .case _ x _ alts => do
      touch x.idx; tick
      for a in alts do if let .default b := a then walk self nparams b
      for a in alts do if let .ctor _ b := a then walk self nparams b

/-- Returns var idx → register for allocated vars; others stay on the stack. -/
def allocate (self : Name) (params : Array Param) (body : FnBody) (regs : Array Nat := allocatable) :
    Std.HashMap Nat Nat := Id.run do
  let walkAll : LM Unit := do
    for p in params do touch p.x.idx
    walk self params.size body
  let ((), s) := walkAll.run { addrs := (scanDefs body).2 }
  let endPos := s.pos + 1
  let mut ivs : Array (Nat × Nat × Nat) := #[]   -- (start, end, var)
  for (v, st) in s.first.toList do
    let isParam := params.any (·.x.idx == v)
    let en := if isParam && s.backEdge then endPos else s.last.getD v st
    ivs := ivs.push (if isParam then 0 else st, en, v)
  ivs := ivs.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.2 < b.2.2))
  let mut free : List Nat := regs.toList
  let mut active : Array (Nat × Nat × Nat) := #[]   -- (end, var, reg)
  let mut out : Std.HashMap Nat Nat := {}
  for (st, en, v) in ivs do
    -- expire
    let (done, keep) := active.partition (fun (e, _, _) => e < st)
    for (_, _, r) in done do free := r :: free
    active := keep
    match free with
    | r :: rest =>
      free := rest; out := out.insert v r; active := active.push (en, v, r)
    | [] =>
      -- spill: never evict a loop-carried parameter (they are the hottest values in a
      -- self-tail-recursive loop); otherwise evict the active interval ending last.
      let isP (u : Nat) := s.backEdge && params.any (·.x.idx == u)
      let cand := active.zipIdx.foldl (fun acc (a, i) =>
          if isP a.2.1 then acc else
          match acc with
          | none => some (i, a)
          | some (_, b) => if a.1 > b.1 then some (i, a) else acc) none
      match cand with
      | some (i, (e2, v2, r2)) =>
        if e2 > en || isP v then
          out := (out.erase v2).insert v r2
          active := (active.eraseIdx! i).push (en, v, r2)
      | none => pure ()
  return out

end Lsc.RA
