/-
  Lean IR (Lean.IR.Decl) → x86-64 machine code.
  Naive but simple: every IR variable lives in a stack slot; rax/rcx/rdx/... are scratch.
  Calling convention (private): caller pushes args right-to-left, callee finds arg k at [rbp+16+8k],
  result in rax, caller pops args. Self tail calls become jumps.
-/
import Lean
import Lsc.X64
open Lean IR
open Lsc.X64

namespace Lsc.CG

structure FnCtx where
  name     : Name
  params   : Array Param
  bodyLbl  : Nat
  deriving Inhabited

structure CGState where
  asm       : AsmState := {}
  funLabels : Std.HashMap Name Nat := {}
  worklist  : Array Name := #[]
  strings   : Array (Nat × String) := #[]
  jps       : Std.HashMap Nat (Nat × Array Param) := {}
  globalsLbl : Nat := 0
  emitted   : Std.HashSet Name := {}

abbrev CG := ReaderT (Std.HashMap Name Decl) (StateT CGState (Except String))

def asm (x : AsmM α) : CG α := do
  let s ← get
  match x.run s.asm with
  | .ok (a, s') => set { s with asm := s' }; return a
  | .error e => throw e

def fail (msg : String) : CG α := throw msg

def funLabel (n : Name) : CG Nat := do
  match (← get).funLabels.get? n with
  | some l => return l
  | none =>
    let l ← asm newLabel
    modify fun s => { s with funLabels := s.funLabels.insert n l, worklist := s.worklist.push n }
    return l

def loc (f : FnCtx) (v : VarId) : Int :=
  match f.params.findIdx? (·.x == v) with
  | some k => 16 + 8 * (k : Int)
  | none   => -8 * (v.idx : Int)

def loadVar (f : FnCtx) (r : Reg) (v : VarId) : CG Unit := asm (loadQ r rbp (loc f v))
def loadArg (f : FnCtx) (r : Reg) : Arg → CG Unit
  | .var v => loadVar f r v
  | .erased => asm (movRI r 1)
def storeVar (f : FnCtx) (v : VarId) (r : Reg := rax) : CG Unit := asm (storeQ rbp (loc f v) r)

def argVar (f : FnCtx) (ys : Array Arg) (i : Nat) (r : Reg) : CG Unit := loadArg f r ys[i]!

def widthOf (pfx : String) : Option Nat :=
  match pfx with
  | "UInt8" => some 8 | "UInt16" => some 16 | "UInt32" => some 32
  | "UInt64" => some 64 | "USize" => some 64 | _ => none

def tyWidth : IRType → Option Nat
  | .uint8 => some 8 | .uint16 => some 16 | .uint32 => some 32
  | .uint64 => some 64 | .usize => some 64 | _ => none

/-- Width-specific load/store at [base+d]. -/
def loadW (w : Nat) (dst base : Reg) (d : Int) : AsmM Unit :=
  match w with | 8 => load8 dst base d | 16 => load16 dst base d | 32 => load32 dst base d | _ => loadQ dst base d
def storeW (w : Nat) (base : Reg) (d : Int) (src : Reg) : AsmM Unit :=
  match w with | 8 => store8 base d src | 16 => store16 base d src | 32 => store32 base d src | _ => storeQ base d src

/-- Lower Lean stdlib scalar primitives (`UInt64.add` …). Returns false if not a builtin. -/
def lowerBuiltin (f : FnCtx) (c : Name) (ys : Array Arg) : CG Bool := do
  let .str (.str .anonymous pre) op := c | return false
  let some w := widthOf pre | return false
  let bin (k : CG Unit) : CG Bool := do argVar f ys 0 rax; argVar f ys 1 rcx; k; return true
  match op with
  | "add" => bin (asm do addRR rax rcx; truncRax w)
  | "sub" => bin (asm do subRR rax rcx; truncRax w)
  | "mul" => bin (asm do imulRR rax rcx; truncRax w)
  | "land" => bin (asm (andRR rax rcx))
  | "lor"  => bin (asm (orRR rax rcx))
  | "xor"  => bin (asm (xorRR rax rcx))
  | "shiftLeft"  => bin (asm do andRI rcx (w-1); shlCl rax; truncRax w)
  | "shiftRight" => bin (asm do andRI rcx (w-1); shrCl rax)
  | "div" => bin (asm do
      let z ← newLabel; let e ← newLabel
      testRR rcx rcx; jcc ccE z; xorRR rdx rdx; divR rcx; jmp e
      bind z; xorRR rax rax; bind e)
  | "mod" => bin (asm do
      let z ← newLabel
      testRR rcx rcx; jcc ccE z; xorRR rdx rdx; divR rcx; movRR rax rdx; bind z)
  | "decEq" => bin (asm do cmpRR rax rcx; setccRax ccE)
  | "decLt" => bin (asm do cmpRR rax rcx; setccRax ccB)
  | "decLe" => bin (asm do cmpRR rax rcx; setccRax ccBE)
  | "complement" => do argVar f ys 0 rax; asm (do notR rax; truncRax w); return true
  | "neg" => do argVar f ys 0 rax; asm (do negR rax; truncRax w); return true
  | "toUInt8"  => do argVar f ys 0 rax; asm (truncRax 8); return true
  | "toUInt16" => do argVar f ys 0 rax; asm (truncRax 16); return true
  | "toUInt32" => do argVar f ys 0 rax; asm (truncRax 32); return true
  | "toUInt64" | "toUSize" => do argVar f ys 0 rax; return true
  | _ => return false

def emitSyscall (f : FnCtx) (ys : Array Arg) : CG Unit := do
  -- syscall6 n a1..a6 w
  argVar f ys 1 rdi; argVar f ys 2 rsi; argVar f ys 3 rdx
  argVar f ys 4 r10; argVar f ys 5 r8; argVar f ys 6 r9; argVar f ys 0 rax
  asm syscall

/-- Compiler intrinsics: Lean declares them as `@[extern "lsc_*"] opaque LSC.*`. -/
def lowerIntrinsic (f : FnCtx) (c : Name) (ys : Array Arg) : CG Bool := do
  let .str (.str .anonymous "LSC") op := c | return false
  let ld (w : Nat) : CG Bool := do argVar f ys 0 rcx; asm (loadW w rax rcx 0); return true
  let st (w : Nat) : CG Bool := do
    argVar f ys 0 rcx; argVar f ys 1 rdx; asm (storeW w rcx 0 rdx); argVar f ys 2 rax; return true
  match op with
  | "syscall6" => emitSyscall f ys; return true
  | "load8" => ld 8 | "load16" => ld 16 | "load32" => ld 32 | "load64" => ld 64
  | "store8" => st 8 | "store16" => st 16 | "store32" => st 32 | "store64" => st 64
  | "xadd64" => do argVar f ys 0 rdi; argVar f ys 1 rax; asm (lockXadd rdi rax); return true
  | "xchg64" => do argVar f ys 0 rdi; argVar f ys 1 rax; asm (xchgM rdi rax); return true
  | "cas64" => do argVar f ys 0 rdi; argVar f ys 1 rax; argVar f ys 2 rsi; asm (lockCmpxchg rdi rsi); return true
  | "mfence" => do asm mfence; argVar f ys 0 rax; return true
  | "pause" => do asm pause; argVar f ys 0 rax; return true
  | "rdtsc" => do asm (do lfence; rdtsc; shlI rdx 32; orRR rax rdx); return true
  | "futexWait" => do  -- futex(addr, FUTEX_WAIT, expected, NULL)
      argVar f ys 0 rdi; asm (movRI rsi 0); argVar f ys 1 rdx; asm (do movRI r10 0; movRI rax 202; syscall)
      return true
  | "futexWake" => do  -- futex(addr, FUTEX_WAKE, n)
      argVar f ys 0 rdi; asm (movRI rsi 1); argVar f ys 1 rdx; asm (do movRI r10 0; movRI rax 202; syscall)
      return true
  | "after" => do argVar f ys 1 rax; return true
  | "globals" => do let g := (← get).globalsLbl; asm (leaRip rax g); return true
  | "writeStr" => do   -- write(fd, s.data, s.size-1)
      argVar f ys 1 rsi; asm (do loadQ rdx rsi 8; subRI rdx 1; addRI rsi 32)
      argVar f ys 0 rdi; asm (do movRI rax 1; syscall)
      return true
  | _ => fail s!"unknown intrinsic {c}"

def pushArgs (f : FnCtx) (ys : Array Arg) : CG Unit := do
  for y in ys.reverse do loadArg f rax y; asm (push rax)

def callFn (f : FnCtx) (c : Name) (ys : Array Arg) : CG Unit := do
  let l ← funLabel c
  pushArgs f ys
  asm (call l)
  if ys.size > 0 then asm (addRI rsp (8 * ys.size))

def allocObj (bytes : Nat) : CG Unit := do
  let l ← funLabel `LscRt.alloc
  asm do movRI rax bytes; push rax; call l; addRI rsp 8

def emitCtor (f : FnCtx) (i : CtorInfo) (ys : Array Arg) : CG Unit := do
  if i.size == 0 && i.usize == 0 && i.ssize == 0 then
    asm (movRI rax (2 * i.cidx + 1)); return
  let total := 8 + 8 * (i.size + i.usize) + i.ssize
  allocObj total
  let hdr := 1 ||| (i.size <<< 48) ||| (i.cidx <<< 56)
  asm do movRI rcx hdr; storeQ rax 0 rcx
  for j in [0:ys.size] do
    loadArg f rcx ys[j]!; asm (storeQ rax (8 + 8 * j) rcx)

def lowerExpr (f : FnCtx) (ty : IRType) : IR.Expr → CG Unit
  | .lit (.num n) => do
      match ty with
      | .object | .tobject | .tagged =>
        if n < 2^62 then asm (movRI rax (2*n+1)) else fail "big Nat literal unsupported"
      | _ => asm (movRI rax n)
  | .lit (.str s) => do
      let l ← asm newLabel
      modify fun st => { st with strings := st.strings.push (l, s) }
      asm (leaRip rax l)
  | .fap c ys => do
      if ← lowerBuiltin f c ys then return
      if ← lowerIntrinsic f c ys then return
      match (← read).get? c with
      | some (.fdecl ..) => callFn f c ys
      | some (.extern ..) => fail s!"extern `{c}` has no lsc lowering"
      | none => fail s!"unsupported callee `{c}` (not in this program, not a builtin)"
  | .ctor i ys => emitCtor f i ys
  | .reuse _ i _ ys => emitCtor f i ys     -- no RC ⇒ never reuse in place, always fresh
  | .reset _ _ => asm (movRI rax 1)        -- "not exclusive" (box 0)
  | .proj i x => do loadVar f rcx x; asm (loadQ rax rcx (8 + 8*i))
  | .uproj i x => do loadVar f rcx x; asm (loadQ rax rcx (8 + 8*i))
  | .sproj n off x => do
      let some w := tyWidth ty | fail s!"sproj of type {format ty} unsupported"
      loadVar f rcx x; asm (loadW w rax rcx (8 + 8*n + off))
  | .box bty x => do
      match bty with
      | .uint8 | .uint16 | .uint32 => do loadVar f rax x; asm do shlI rax 1; orRI rax 1
      | .uint64 | .usize => do
          allocObj 16
          asm do movRI rcx (1 ||| (245 <<< 56)); storeQ rax 0 rcx
          loadVar f rcx x; asm (storeQ rax 8 rcx)
      | _ => loadVar f rax x
  | .unbox x => do
      loadVar f rax x
      match ty with
      | .uint64 | .usize => asm (loadQ rax rax 8)
      | _ => asm (shrI rax 1)
  | .isShared _ => asm (movRI rax 1)
  | .pap c _ => fail s!"closures (pap {c}) unsupported"
  | .ap _ _ => fail "closure application unsupported"

def parallelAssign (f : FnCtx) (dsts : Array Param) (ys : Array Arg) : CG Unit := do
  for y in ys do loadArg f rax y; asm (push rax)
  for p in dsts.reverse do asm (pop rax); storeVar f p.x

def epilogue : AsmM Unit := do movRR rsp rbp; pop rbp; ret

partial def emitBody (f : FnCtx) : FnBody → CG Unit
  | .vdecl x ty (.fap c ys) (.ret (.var r)) =>
    if c == f.name && r == x && ys.size == f.params.size then do
      parallelAssign f f.params ys; asm (jmp f.bodyLbl)
    else do
      lowerExpr f ty (.fap c ys); storeVar f x; asm epilogue
  | .vdecl x ty e b => do lowerExpr f ty e; storeVar f x; emitBody f b
  | .jdecl j xs v b => do
      let l ← asm newLabel
      modify fun s => { s with jps := s.jps.insert j.idx (l, xs) }
      emitBody f b
      asm (bind l); emitBody f v
  | .jmp j ys => do
      let some (l, xs) := (← get).jps.get? j.idx | fail "unknown join point"
      parallelAssign f xs ys; asm (jmp l)
  | .set x i y b => do loadVar f rcx x; loadArg f rdx y; asm (storeQ rcx (8+8*i) rdx); emitBody f b
  | .uset x i y b => do loadVar f rcx x; loadVar f rdx y; asm (storeQ rcx (8+8*i) rdx); emitBody f b
  | .sset x n off y ty b => do
      let some w := tyWidth ty | fail s!"sset of {format ty} unsupported"
      loadVar f rcx x; loadVar f rdx y; asm (storeW w rcx (8+8*n+off) rdx); emitBody f b
  | .setTag x cidx b => do loadVar f rcx x; asm (do movRI rdx cidx; store8 rcx 7 rdx); emitBody f b
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => emitBody f b   -- no RC: arena lifetime
  | .ret a => do loadArg f rax a; asm epilogue
  | .unreachable => asm ud2
  | .case _ x xty alts => do
      loadVar f rax x
      match xty with
      | .object | .tobject | .tagged => asm do
          let tg ← newLabel; let dn ← newLabel
          movRR rcx rax; andRI rcx 1; testRR rcx rcx; jcc ccNE tg
          load8 rax rax 7; jmp dn
          bind tg; shrI rax 1; bind dn
      | _ => pure ()
      let mut targets : Array (Nat × FnBody) := #[]
      let mut dflt : Option FnBody := none
      for a in alts do
        match a with
        | .ctor info b => do
            let l ← asm newLabel
            asm do movRI rcx info.cidx; cmpRR rax rcx; jcc ccE l
            targets := targets.push (l, b)
        | .default b => dflt := some b
      match dflt with
      | some b => emitBody f b
      | none => asm ud2
      for (l, b) in targets do asm (bind l); emitBody f b

partial def maxVarBody : FnBody → Nat
  | .vdecl x _ _ b => max x.idx (maxVarBody b)
  | .jdecl _ xs v b => xs.foldl (fun m p => max m p.x.idx) (max (maxVarBody v) (maxVarBody b))
  | .case _ _ _ alts => alts.foldl (fun m a => max m (maxVarBody a.body)) 0
  | .ret _ | .jmp .. | .unreachable => 0
  | b => maxVarBody b.body

def emitFn (n : Name) : CG Unit := do
  let some d := (← read).get? n | fail s!"unsupported callee `{n}` (no IR in this program)"
  let .fdecl _ xs _ body _ := d | fail s!"`{n}` is extern without lowering"
  let l ← funLabel n
  let bl ← asm newLabel
  let f : FnCtx := { name := n, params := xs, bodyLbl := bl }
  let frame := ((maxVarBody body + 2) * 8 + 15) / 16 * 16
  asm do bind l; push rbp; movRR rbp rsp; subRI rsp frame; bind bl
  emitBody f body

def leStr (n w : Nat) : List UInt8 := (List.range w).map fun i => ((n >>> (8*i)) % 256).toUInt8

/-- Whole-program compile starting at `LscRt.start`. Returns flat image (code+data) and entry offset 0. -/
def compileProgram (decls : Array Decl) (globalsSize : Nat := 65536) : Except String ByteArray := do
  let m : Std.HashMap Name Decl := decls.foldl (fun m d => m.insert d.name d) {}
  let prog : CG Unit := do
    let g ← asm newLabel
    modify fun s => { s with globalsLbl := g }
    -- _start: call LscRt.start(0); ud2
    let st ← funLabel `LscRt.start
    asm do movRI rax 0; push rax; call st; ud2
    let mut i := 0
    while i < (← get).worklist.size do
      let n := (← get).worklist[i]!
      emitFn n
      i := i + 1
    -- data: string objects (lean_string_object layout), then globals
    for (l, s) in (← get).strings do
      asm do
        while (← pos) % 8 != 0 do byte 0
        bind l
        le64 (249 <<< 56)              -- header: rc=0 (persistent), tag=LeanString
        le64 (s.utf8ByteSize + 1); le64 (s.utf8ByteSize + 1); le64 s.length
        for b in s.toUTF8.toList do byte b.toNat
        byte 0
    asm do
      while (← pos) % 64 != 0 do byte 0
      bind g
      for _ in [0:globalsSize] do byte 0
  let (_, s) ← (prog.run m).run {}
  X64.resolve s.asm

end Lsc.CG
