/-
  IR-level inliner for small, non-recursive functions.

    let x : ty := g ys; b
  becomes
    block jk (x : ty) := b;
    block je (ps') := body_g'   -- callee body, vars/jps renamed, `ret a` ↦ `jmp jk a`
    jmp je ys
  Join points bind the parameters, so no copy instruction is needed, and every jump stays
  forward in lsc's layout (which the linear-scan allocator relies on).
-/
import Lean
open Lean IR

namespace Lsc.Inline

partial def size : FnBody → Nat
  | .vdecl _ _ _ b => 1 + size b
  | .jdecl _ _ v b => 1 + size v + size b
  | .case _ _ _ alts => 1 + alts.foldl (fun n a => n + size a.body) 0
  | .ret _ | .jmp .. | .unreachable => 1
  | b => 1 + size b.body

partial def calls (g : Name) : FnBody → Bool
  | .vdecl _ _ (.fap c _) b | .vdecl _ _ (.pap c _) b => c == g || calls g b
  | .vdecl _ _ _ b => calls g b
  | .jdecl _ _ v b => calls g v || calls g b
  | .case _ _ _ alts => alts.any (calls g ·.body)
  | .ret _ | .jmp .. | .unreachable => false
  | b => calls g b.body

partial def maxIds : FnBody → Nat × Nat
  | .vdecl x _ _ b => let (v, j) := maxIds b; (max v x.idx, j)
  | .jdecl jp xs v b =>
    let (v1, j1) := maxIds v; let (v2, j2) := maxIds b
    (xs.foldl (fun m p => max m p.x.idx) (max v1 v2), max jp.idx (max j1 j2))
  | .case _ _ _ alts => alts.foldl (fun (v, j) a => let (v', j') := maxIds a.body; (max v v', max j j')) (0, 0)
  | .ret _ | .jmp .. | .unreachable => (0, 0)
  | b => maxIds b.body

structure Ren where
  dv : Nat
  dj : Nat
  retTo : JoinPointId

def rv (r : Ren) (v : VarId) : VarId := ⟨v.idx + r.dv⟩
def ra (r : Ren) : Arg → Arg | .var v => .var (rv r v) | .erased => .erased
def rp (r : Ren) (p : Param) : Param := { p with x := rv r p.x }
def re (r : Ren) : IR.Expr → IR.Expr
  | .ctor i ys => .ctor i (ys.map (ra r))
  | .reset n x => .reset n (rv r x)
  | .reuse x i u ys => .reuse (rv r x) i u (ys.map (ra r))
  | .proj i x => .proj i (rv r x)
  | .uproj i x => .uproj i (rv r x)
  | .sproj n o x => .sproj n o (rv r x)
  | .fap c ys => .fap c (ys.map (ra r))
  | .pap c ys => .pap c (ys.map (ra r))
  | .ap x ys => .ap (rv r x) (ys.map (ra r))
  | .box t x => .box t (rv r x)
  | .unbox x => .unbox (rv r x)
  | .lit l => .lit l
  | .isShared x => .isShared (rv r x)

partial def rb (r : Ren) : FnBody → FnBody
  | .vdecl x t e b => .vdecl (rv r x) t (re r e) (rb r b)
  | .jdecl j xs v b => .jdecl ⟨j.idx + r.dj⟩ (xs.map (rp r)) (rb r v) (rb r b)
  | .set x i y b => .set (rv r x) i (ra r y) (rb r b)
  | .setTag x c b => .setTag (rv r x) c (rb r b)
  | .uset x i y b => .uset (rv r x) i (rv r y) (rb r b)
  | .sset x n o y t b => .sset (rv r x) n o (rv r y) t (rb r b)
  | .inc x n c p b => .inc (rv r x) n c p (rb r b)
  | .dec x n c p b => .dec (rv r x) n c p (rb r b)
  | .del x b => .del (rv r x) (rb r b)
  | .case tid x t alts => .case tid (rv r x) t (alts.map fun
      | .ctor i b => .ctor i (rb r b)
      | .default b => .default (rb r b))
  | .ret a => .jmp r.retTo #[ra r a]
  | .jmp j ys => .jmp ⟨j.idx + r.dj⟩ (ys.map (ra r))
  | .unreachable => .unreachable

structure Cand where
  params : Array Param
  body : FnBody

/-- Inline small non-recursive callees into `body` of `self`. `next` = (next free var, next free jp). -/
partial def inl (cands : Std.HashMap Name Cand) (self : Name) : FnBody → StateM (Nat × Nat) FnBody
  | .vdecl x ty (.fap g ys) b => do
    match cands.get? g with
    | some c =>
      if g == self || ys.size != c.params.size then return .vdecl x ty (.fap g ys) (← inl cands self b) else
      let b' ← inl cands self b
      let (nv, nj) ← get
      let jk : JoinPointId := ⟨nj⟩
      let je : JoinPointId := ⟨nj + 1⟩
      let (mv, mj) := maxIds c.body
      let mv := c.params.foldl (fun m p => max m p.x.idx) mv
      let r : Ren := { dv := nv, dj := nj + 2, retTo := jk }
      set (nv + mv + 1, nj + 2 + mj + 1)
      return .jdecl jk #[{ x := x, borrow := false, ty := ty }] b'
               (.jdecl je (c.params.map (rp r)) (rb r c.body) (.jmp je ys))
    | none => return .vdecl x ty (.fap g ys) (← inl cands self b)
  | .vdecl x ty e b => return .vdecl x ty e (← inl cands self b)
  | .jdecl j xs v b => return .jdecl j xs (← inl cands self v) (← inl cands self b)
  | .case tid x t alts => do
      let alts ← alts.mapM fun
        | .ctor i b => return .ctor i (← inl cands self b)
        | .default b => return .default (← inl cands self b)
      return .case tid x t alts
  | .ret a => return .ret a
  | .jmp j ys => return .jmp j ys
  | .unreachable => return .unreachable
  | b => do let k ← inl cands self b.body; return b.setBody k

def run (decls : Array Decl) (threshold : Nat := 40) (rounds : Nat := 2) : Array Decl := Id.run do
  let mut ds := decls
  for _ in [0:rounds] do
    let cands : Std.HashMap Name Cand := ds.foldl (fun m d =>
      match d with
      | .fdecl f xs _ b _ =>
        if size b ≤ threshold && !calls f b && f != `LscRt.start && f != `LscRt.alloc then
          m.insert f { params := xs, body := b } else m
      | _ => m) {}
    ds := ds.map fun d =>
      match d with
      | .fdecl f xs ty b info =>
        let (mv, mj) := maxIds b
        let mv := xs.foldl (fun m p => max m p.x.idx) mv
        let (b', _) := (inl cands f b).run (mv + 1, mj + 1)
        .fdecl f xs ty b' info
      | d => d
  return ds

end Lsc.Inline
