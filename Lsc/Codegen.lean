/-
  Lean IR (Lean.IR.Decl) → x86-64 machine code.
  Naive but simple: every IR variable lives in a stack slot; rax/rcx/rdx/... are scratch.
  Calling convention (private): caller pushes args right-to-left, callee finds arg k at [rbp+16+8k],
  result in rax, caller pops args. Self tail calls become jumps.
-/
import Lean
import Lsc.X64
import Lsc.RegAlloc
open Lean IR
open Lsc.X64

namespace Lsc.CG

structure FnCtx where
  name     : Name
  params   : Array Param
  bodyLbl  : Nat
  /-- var idx → register (linear scan); absent ⇒ stack slot -/
  homes    : Std.HashMap Nat Nat := {}
  /-- registers this function uses (saved/restored: callee-saved ABI) -/
  used     : Array Nat := #[]
  /-- registers saved in the prologue / restored in every epilogue -/
  saved    : Array Nat := #[]
  /-- rbp displacement of the callee-save area / syscall-save area -/
  saveBase : Int := 0
  /-- scalar literal vars (value < 2^31) → value, for immediate operands -/
  consts   : Std.HashMap Nat Nat := {}
  /-- vars defined as `UInt64.add b k` with literal k < 2^31 → (b, k), for [b+k] addressing -/
  addrs    : Std.HashMap Nat (VarId × Nat) := {}
  sysBase  : Int := 0
  deriving Inhabited

structure CGState where
  asm       : AsmState := {}
  funLabels : Std.HashMap Name Nat := {}
  worklist  : Array Name := #[]
  strings   : Array (Nat × String) := #[]
  jps       : Std.HashMap Nat (Nat × Array Param) := {}
  globalsLbl : Nat := 0
  emitted   : Std.HashSet Name := {}
  useRA     : Bool := true

abbrev CG := ReaderT (Std.HashMap Name Decl) (StateT CGState (Except String))

def asm (x : AsmM α) : CG α := do
  let s ← get
  match x.run s.asm with
  | .ok (a, s') => set { s with asm := s' }; return a
  | .error e => throw e

def fail (msg : String) : CG α := throw msg

def applyName : Name := `_lsc.apply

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

def loadVar (f : FnCtx) (r : Reg) (v : VarId) : CG Unit :=
  match f.homes.get? v.idx with
  | some s => if s == r then pure () else asm (movRR r s)
  | none => asm (loadQ r rbp (loc f v))
def loadArg (f : FnCtx) (r : Reg) : Arg → CG Unit
  | .var v => loadVar f r v
  | .erased => asm (movRI r 1)
def storeVar (f : FnCtx) (v : VarId) (r : Reg := rax) : CG Unit :=
  match f.homes.get? v.idx with
  | some s => if s == r then pure () else asm (movRR s r)
  | none => asm (storeQ rbp (loc f v) r)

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
  let immOf : Option Nat := match ys[1]?.getD .erased with
    | .var v => f.consts.get? v.idx
    | .erased => none
  -- reg-imm fast path for common ops
  let binI (k : Int → AsmM Unit) (slow : CG Bool) : CG Bool := do
    match immOf with
    | some n => do argVar f ys 0 rax; asm (k n); return true
    | none => slow
  match op with
  | "add" => binI (fun n => do addRI rax n; truncRax w) (bin (asm do addRR rax rcx; truncRax w))
  | "sub" => binI (fun n => do subRI rax n; truncRax w) (bin (asm do subRR rax rcx; truncRax w))
  | "land" => binI (fun n => andRI rax n) (bin (asm (andRR rax rcx)))
  | "lor"  => binI (fun n => orRI rax n) (bin (asm (orRR rax rcx)))
  | "xor"  => binI (fun n => xorRI rax n) (bin (asm (xorRR rax rcx)))
  | "shiftLeft" =>
      binI (fun n => do shlI rax (n.toNat % w); truncRax w) (bin (asm do andRI rcx (w-1); shlCl rax; truncRax w))
  | "shiftRight" => binI (fun n => shrI rax (n.toNat % w)) (bin (asm do andRI rcx (w-1); shrCl rax))
  | "decEq" => binI (fun n => do cmpRI rax n; setccRax ccE) (bin (asm do cmpRR rax rcx; setccRax ccE))
  | "decLt" => binI (fun n => do cmpRI rax n; setccRax ccB) (bin (asm do cmpRR rax rcx; setccRax ccB))
  | "decLe" => binI (fun n => do cmpRI rax n; setccRax ccBE) (bin (asm do cmpRR rax rcx; setccRax ccBE))
  | "mul" => bin (asm do imulRR rax rcx; truncRax w)
  | "div" => bin (asm do
      let z ← newLabel; let e ← newLabel
      testRR rcx rcx; jcc ccE z; xorRR rdx rdx; divR rcx; jmp e
      bind z; xorRR rax rax; bind e)
  | "mod" => bin (asm do
      let z ← newLabel
      testRR rcx rcx; jcc ccE z; xorRR rdx rdx; divR rcx; movRR rax rdx; bind z)
  | "complement" => do argVar f ys 0 rax; asm (do notR rax; truncRax w); return true
  | "neg" => do argVar f ys 0 rax; asm (do negR rax; truncRax w); return true
  | "toUInt8"  => do argVar f ys 0 rax; asm (truncRax 8); return true
  | "toUInt16" => do argVar f ys 0 rax; asm (truncRax 16); return true
  | "toUInt32" => do argVar f ys 0 rax; asm (truncRax 32); return true
  | "toUInt64" | "toUSize" => do argVar f ys 0 rax; return true
  | "toNat" => do   -- small Nat only (< 2^62); larger traps
      argVar f ys 0 rax
      asm do
        let ok ← newLabel
        movRR rcx rax; shrI rcx 62; testRR rcx rcx; jcc ccE ok; ud2; bind ok
        shlI rax 1; orRI rax 1
      return true
  | "ofNat" => do argVar f ys 0 rax; asm (do shrI rax 1; truncRax w); return true
  | _ => return false

/-- `Nat` as tagged small integers (2n+1, n < 2^62). Overflow into bignum traps (ud2):
    lsc has no bignum runtime yet. -/
def lowerNat (f : FnCtx) (c : Name) (ys : Array Arg) : CG Bool := do
  let .str (.str .anonymous "Nat") op := c | return false
  let bin (k : AsmM Unit) : CG Bool := do argVar f ys 0 rax; argVar f ys 1 rcx; asm k; return true
  let trapO : AsmM Unit := do let ok ← newLabel; jcc 1 ok; ud2; bind ok   -- jno ok
  let untag2 : AsmM Unit := do shrI rax 1; shrI rcx 1
  match op with
  | "add" => bin do subRI rax 1; addRR rax rcx; trapO
  | "sub" => bin do
      let z ← newLabel; let e ← newLabel
      cmpRR rax rcx; jcc ccB z; subRR rax rcx; orRI rax 1; jmp e
      bind z; movRI rax 1; bind e
  | "mul" => bin do untag2; imulRR rax rcx; trapO; addRR rax rax; trapO; orRI rax 1
  | "div" => bin do
      let z ← newLabel; let e ← newLabel
      untag2; testRR rcx rcx; jcc ccE z; xorRR rdx rdx; divR rcx; jmp e
      bind z; xorRR rax rax; bind e; shlI rax 1; orRI rax 1
  | "mod" => bin do
      let z ← newLabel
      untag2; testRR rcx rcx; jcc ccE z; xorRR rdx rdx; divR rcx; movRR rax rdx
      bind z; shlI rax 1; orRI rax 1
  | "decEq" | "beq" => bin do cmpRR rax rcx; setccRax ccE
  | "decLt" | "blt" => bin do cmpRR rax rcx; setccRax ccB
  | "decLe" | "ble" => bin do cmpRR rax rcx; setccRax ccBE
  | "land" => bin (andRR rax rcx)
  | "lor" => bin (orRR rax rcx)
  | "xor" => bin do xorRR rax rcx; orRI rax 1
  | "shiftRight" => bin do untag2; shrCl rax; shlI rax 1; orRI rax 1
  | "succ" => do argVar f ys 0 rax; asm (do addRI rax 2; trapO); return true
  | "pred" => do
      argVar f ys 0 rax
      asm do let z ← newLabel; cmpRI rax 1; jcc ccE z; subRI rax 2; bind z
      return true
  | "toUInt64" | "toUSize" => do argVar f ys 0 rax; asm (shrI rax 1); return true
  | "toUInt8" => do argVar f ys 0 rax; asm (do shrI rax 1; truncRax 8); return true
  | "toUInt16" => do argVar f ys 0 rax; asm (do shrI rax 1; truncRax 16); return true
  | "toUInt32" => do argVar f ys 0 rax; asm (do shrI rax 1; truncRax 32); return true
  | _ => return false

inductive AConv | raw | untag | const (n : Nat)

/-- Array / ByteArray externs → Lean runtime (rt/Runtime.lean, `LscRt.arr*`).
    (runtime fn, args as (source index | constant, conversion), retag result as Nat?) -/
def arrayMap (c : Name) : Option (Name × List AConv × List (Option Nat) × Bool) :=
  -- args: list of source positions (none ⇒ use the const in the parallel AConv)
  let A := AConv.raw; let U := AConv.untag; let K := AConv.const
  match c.toString with
  | "Array.mkEmpty" | "Array.emptyWithCapacity" => some (`LscRt.arrMk, [K 8, U], [none, some 1], false)
  | "Array.empty" => some (`LscRt.arrMk, [K 8, K 0], [none, none], false)
  | "Array.push" => some (`LscRt.arrPush, [K 8, A, A], [none, some 1, some 2], false)
  | "Array.size" => some (`LscRt.arrSize, [A], [some 1], true)
  | "Array.usize" => some (`LscRt.arrSize, [A], [some 1], false)
  | "Array.get!InternalBorrowed" | "Array.get!Internal" =>
      some (`LscRt.arrGetD, [K 8, A, U, A], [none, some 2, some 3, some 1], false)
  | "Array.getInternalBorrowed" | "Array.getInternal" =>
      some (`LscRt.arrGet, [K 8, A, U], [none, some 1, some 2], false)
  | "Array.uget" => some (`LscRt.arrGet, [K 8, A, A], [none, some 1, some 2], false)
  | "Array.set!" | "Array.setIfInBounds" => some (`LscRt.arrSet, [K 8, A, U, A], [none, some 1, some 2, some 3], false)
  | "Array.setInternal" | "Array.set" => some (`LscRt.arrSet, [K 8, A, U, A], [none, some 1, some 2, some 3], false)
  | "Array.uset" => some (`LscRt.arrSet, [K 8, A, A, A], [none, some 1, some 2, some 3], false)
  | "Array.pop" => some (`LscRt.arrPop, [K 8, A], [none, some 1], false)
  | "ByteArray.mkEmpty" | "ByteArray.emptyWithCapacity" => some (`LscRt.arrMk, [K 1, U], [none, some 0], false)
  | "ByteArray.empty" => some (`LscRt.arrMk, [K 1, K 0], [none, none], false)
  | "ByteArray.push" => some (`LscRt.arrPush, [K 1, A, A], [none, some 0, some 1], false)
  | "ByteArray.size" => some (`LscRt.arrSize, [A], [some 0], true)
  | "ByteArray.usize" => some (`LscRt.arrSize, [A], [some 0], false)
  | "ByteArray.get" => some (`LscRt.arrGet, [K 1, A, U], [none, some 0, some 1], false)
  | "ByteArray.get!" => some (`LscRt.arrGetD, [K 1, A, U, K 0], [none, some 0, some 1, none], false)
  | "ByteArray.uget" => some (`LscRt.arrGet, [K 1, A, A], [none, some 0, some 1], false)
  | "ByteArray.set!" | "ByteArray.set" => some (`LscRt.arrSet, [K 1, A, U, A], [none, some 0, some 1, some 2], false)
  | "ByteArray.uset" => some (`LscRt.arrSet, [K 1, A, A, A], [none, some 0, some 1, some 2], false)
  | "ByteArray.pop" => some (`LscRt.arrPop, [K 1, A], [none, some 0], false)
  | _ => none

def lowerArray (f : FnCtx) (c : Name) (ys : Array Arg) : CG Bool := do
  let some (rt, convs, srcs, retag) := arrayMap c | return false
  let l ← funLabel rt
  let items := (convs.zip srcs).toArray
  for (cv, src) in items.reverse do
    match cv, src with
    | .const n, _ => asm (movRI rax n)
    | .untag, some i => do argVar f ys i rax; asm (shrI rax 1)
    | _, some i => argVar f ys i rax
    | _, none => asm (movRI rax 0)
    asm (push rax)
  asm (call l); asm (addRI rsp (8 * items.size))
  if retag then asm (do shlI rax 1; orRI rax 1)
  return true

def sysRegs : Array Reg := #[rdi, rsi, rdx, r10, r8, r9]

/-- Generic syscall: `vals[i]` leaves syscall arg i in rax. Allocated registers that the syscall
    ABI overwrites (rdi rsi r8 r9 r10) are saved to the frame and restored; rax = result. -/
def emitSyscallWith (f : FnCtx) (nr : Nat) (vals : Array (CG Unit)) : CG Unit := do
  let clob := Lsc.RA.allocatable.filter (fun r => sysRegs.contains r)
  for r in clob do asm (storeQ rbp (f.sysBase - 8 * (r : Int)) r)
  for v in vals do v; asm (push rax)
  for i in (List.range vals.size).reverse do asm (pop sysRegs[i]!)
  asm do movRI rax nr; syscall
  for r in clob do asm (loadQ r rbp (f.sysBase - 8 * (r : Int)))

def emitSyscall (f : FnCtx) (ys : Array Arg) : CG Unit := do
  -- syscall6 n a1..a6 w : number may be dynamic
  let clob := Lsc.RA.allocatable.filter (fun r => sysRegs.contains r)
  for r in clob do asm (storeQ rbp (f.sysBase - 8 * (r : Int)) r)
  for i in [1:7] do argVar f ys i rax; asm (push rax)
  argVar f ys 0 rax; asm (movRR r11 rax)
  for i in (List.range 6).reverse do asm (pop sysRegs[i]!)
  asm do movRR rax r11; syscall
  for r in clob do asm (loadQ r rbp (f.sysBase - 8 * (r : Int)))

/- Lowering for the SIMD2 intrinsic families (xmm forms, VAES/VPCLMUL 256, AVX-512 EVEX,
   SHA-NI), split out of `lowerIntrinsic` so its match stays small enough to elaborate.
   `k` reads a literal vector-register argument, `memArg` resolves a memory argument. -/
set_option maxHeartbeats 1600000 in
def lowerSimdNew (f : FnCtx) (c : Name) (op : String) (ys : Array Arg)
    (k : Nat → CG Nat) (memArg : Nat → CG (Reg × Int)) : CG Unit := do
  match op with
  -- 128-bit (xmm) forms for the SHA-NI state/message plumbing
  | "vadd32xm" => do
      let r ← k 0; let a ← k 1; let (b, d) ← memArg 2
      asm (vRM 1 1 0 0xFE r a b d)
  | "vadd32x" | "vshufbx" | "vunpacklo64" | "vunpackhi64" => do
      let r ← k 0; let a ← k 1; let b ← k 2
      let (mm, opc) := match op with
        | "vadd32x" => (1, 0xFE) | "vshufbx" => (2, 0x00)
        | "vunpacklo64" => (1, 0x6C) | _ => (1, 0x6D)
      asm (vRRR mm 1 0 opc r a b)
  | "vsrl32x" | "vsll32x" => do
      let r ← k 0; let a ← k 1
      let n ← match ys[2]! with
        | .var v => match f.consts.get? v.idx with | some n => pure n | none => fail s!"{c}: shift must be a literal"
        | _ => fail s!"{c}: shift must be a literal"
      asm (vShiftI 0x72 (if op == "vsrl32x" then 2 else 6) r a n)
  | "vshufd" | "vpalignr" => do
      let r ← k 0; let a ← k 1
      let n ← match ys[2]! with
        | .var v => match f.consts.get? v.idx with | some n => pure n | none => fail s!"{c}: imm must be a literal"
        | _ => fail s!"{c}: imm must be a literal"
      if op == "vshufd" then
        asm (do vexOp r a 0 1 1 0 false 0x70; byte (modrm 3 r a); byte (n % 256))
      else
        let b ← k 2
        let n ← match ys[3]! with
          | .var v => match f.consts.get? v.idx with | some n => pure n | none => fail s!"{c}: imm must be a literal"
          | _ => fail s!"{c}: imm must be a literal"
        asm (do vRRR 3 1 0 0x0F r a b; byte (n % 256))
  -- VAES / VPCLMULQDQ at 256-bit (VEX forms)
  | "vaesenc256" | "vaesenclast256" => do
      let r ← k 0; let a ← k 1; let b ← k 2
      asm (vRRR 2 1 1 (if op == "vaesenc256" then 0xDC else 0xDD) r a b)
  | "vaesenc256m" | "vaesenclast256m" => do
      let r ← k 0; let a ← k 1; let (b, d) ← memArg 2
      asm (vRM 2 1 1 (if op == "vaesenc256m" then 0xDC else 0xDD) r a b d)
  | "vclmul256" => do
      let r ← k 0; let a ← k 1; let b ← k 2
      let n ← match ys[3]! with
        | .var v => match f.consts.get? v.idx with | some n => pure n | none => fail s!"{c}: imm must be a literal"
        | _ => fail s!"{c}: imm must be a literal"
      asm (do vRRR 3 1 1 0x44 r a b; byte (n % 256))
  -- AVX-512 (EVEX) forms; zmm registers may go to 31
  | "vload512" | "vstore512" | "vbcast32z" | "vbcast64z" => do
      let r ← k 0; let (b, d) ← memArg 1
      asm (match op with
        | "vload512" => eRM 1 2 true 0x6F r 0 b d
        | "vstore512" => eRM 1 2 true 0x7F r 0 b d
        | "vbcast32z" => eRM 2 1 false 0x58 r 0 b d
        | _ => eRM 2 1 true 0x59 r 0 b d)
  | "vsrl32z" | "vsll32z" | "vsrl64z" | "vsll64z" => do
      let r ← k 0; let a ← k 1
      let n ← match ys[2]! with
        | .var v => match f.consts.get? v.idx with | some n => pure n | none => fail s!"{c}: shift must be a literal"
        | _ => fail s!"{c}: shift must be a literal"
      let (w, opc, ext) := match op with
        | "vsrl32z" => (false, 0x72, 2) | "vsll32z" => (false, 0x72, 6)
        | "vsrl64z" => (true, 0x73, 2) | _ => (true, 0x73, 6)
      asm (eShiftI 1 w opc ext r a n)
  | "vclmulz" => do
      let r ← k 0; let a ← k 1; let b ← k 2
      let n ← match ys[3]! with
        | .var v => match f.consts.get? v.idx with | some n => pure n | none => fail s!"{c}: imm must be a literal"
        | _ => fail s!"{c}: imm must be a literal"
      asm (do eRRR 3 1 false 0x44 r a b; byte (n % 256))
  | "vadd32z" | "vadd64z" | "vsub64z" | "vxorz" | "vandz" | "vorz" | "vandnz" | "vshufbz"
  | "vpermq" | "vmadd52lo" | "vmadd52hi" | "vaesencz" | "vaesenclastz" => do
      let r ← k 0; let a ← k 1; let b ← k 2
      let (mm, pp, w, opc) := match op with
        | "vadd32z" => (1, 1, false, 0xFE) | "vadd64z" => (1, 1, true, 0xD4)
        | "vsub64z" => (1, 1, true, 0xFB) | "vxorz" => (1, 1, true, 0xEF)
        | "vandz" => (1, 1, true, 0xDB) | "vorz" => (1, 1, true, 0xEB)
        | "vandnz" => (1, 1, true, 0xDF) | "vshufbz" => (2, 1, true, 0x00)
        | "vpermq" => (2, 1, true, 0x36) | "vmadd52lo" => (2, 1, true, 0xB4)
        | "vmadd52hi" => (2, 1, true, 0xB5) | "vaesencz" => (2, 1, false, 0xDC)
        | _ => (2, 1, false, 0xDD)
      asm (eRRR mm pp w opc r a b)
  -- SHA-NI
  | "sha256rnds2" => do
      let r ← k 0; let a ← k 1
      asm (sha256rnds2 r a)
  | "sha256rnds2m" => do
      let r ← k 0; let (b, d) ← memArg 1
      asm (sha256rnds2m r b d)
  | "sha256msg1" => do
      let r ← k 0; let a ← k 1
      asm (sha256msg1 r a)
  | "sha256msg2" => do
      let r ← k 0; let a ← k 1
      asm (sha256msg2 r a)
  | "sha256msg2m" => do
      let r ← k 0; let (b, d) ← memArg 1
      asm (sha256msg2m r b d)
  | _ => fail s!"lowerSimdNew: unknown op {c}"

/- Compiler intrinsics: Lean declares them as `@[extern "lsc_*"] opaque LSC.*`. -/
set_option maxHeartbeats 1600000 in
def lowerIntrinsic (f : FnCtx) (c : Name) (ys : Array Arg) : CG Bool := do
  let .str (.str .anonymous "LSC") op := c | return false
  -- address operand: fold `b + k` into [b + k]; use b's register directly when it has one
  let addr (into : Reg) : CG (Reg × Int) := do
    let (v, k) : Option VarId × Int := match ys[0]! with
      | .var a => match f.addrs.get? a.idx with
        | some (b, k) => (some b, k)
        | none => (some a, 0)
      | .erased => (none, 0)
    match v with
    | some b => match f.homes.get? b.idx with
      | some r => return (r, k)
      | none => do loadVar f into b; return (into, k)
    | none => do asm (movRI into 1); return (into, 0)
  let ld (w : Nat) : CG Bool := do let (b, k) ← addr rcx; asm (loadW w rax b k); return true
  let st (w : Nat) : CG Bool := do
    argVar f ys 1 rdx; let (b, k) ← addr rcx; asm (storeW w b k rdx); argVar f ys 2 rax; return true
  match op with
  | "syscall6" => emitSyscall f ys; return true
  | "load8" => ld 8 | "load16" => ld 16 | "load32" => ld 32 | "load64" => ld 64
  | "store8" => st 8 | "store16" => st 16 | "store32" => st 32 | "store64" => st 64
  | "xadd64" => do argVar f ys 0 rcx; argVar f ys 1 rax; asm (lockXadd rcx rax); return true
  | "xchg64" => do argVar f ys 0 rcx; argVar f ys 1 rax; asm (xchgM rcx rax); return true
  | "cas64" => do argVar f ys 0 rcx; argVar f ys 2 rdx; argVar f ys 1 rax; asm (lockCmpxchg rcx rdx); return true
  | "mfence" => do asm mfence; argVar f ys 0 rax; return true
  | "pause" => do asm pause; argVar f ys 0 rax; return true
  | "rdtsc" => do asm (do lfence; rdtsc; shlI rdx 32; orRR rax rdx); return true
  | "futexWait" => do  -- futex(addr, FUTEX_WAIT, expected, NULL)
      emitSyscallWith f 202 #[argVar f ys 0 rax, asm (movRI rax 0), argVar f ys 1 rax, asm (movRI rax 0)]
      return true
  | "futexWake" => do  -- futex(addr, FUTEX_WAKE, n)
      emitSyscallWith f 202 #[argVar f ys 0 rax, asm (movRI rax 1), argVar f ys 1 rax, asm (movRI rax 0)]
      return true
  | "after" => do argVar f ys 1 rax; return true
  | "afterBytes" => do argVar f ys 1 rax; return true
  -- CPUID: leaf → rax, subleaf → rcx; rbx is allocatable in lsc's ABI, so save/restore it.
  -- rcx/rdx are scratch and are consumed as the result source before the restore.
  | "cpuidA" | "cpuidB" | "cpuidC" | "cpuidD" => do
      asm (push rbx)
      argVar f ys 1 rcx
      argVar f ys 0 rax
      asm cpuid
      match op with
      | "cpuidB" => asm (movRR rax rbx)
      | "cpuidC" => asm (movRR rax rcx)
      | "cpuidD" => asm (movRR rax rdx)
      | _ => pure ()
      asm (pop rbx)
      return true
  | "xgetbv" => do
      asm (push rdx)
      argVar f ys 0 rcx
      asm xgetbv
      asm (do shlI rdx 32; orRR rax rdx)
      asm (pop rdx)
      return true
  -- AVX2 / SSE vector intrinsics on explicit vector registers v0..v15 (ymm/xmm). Register
  -- operands must be literals; the last argument is the token, returned unchanged.
  | "vload" | "vload128" | "vstore" | "vstore128" | "vbcast32" | "vadd32" | "vadd64" | "vxor" | "vand"
  | "vor" | "vandn" | "vshufb" | "vadd32m" | "vsrl32" | "vsll32" | "vsrl64" | "vsll64"
  | "vaesenc" | "vaesenclast" | "vaesencm" | "vaesenclastm" | "vxor128m" | "vclmul"
  | "vadd32x" | "vadd32xm" | "vshufbx" | "vsrl32x" | "vsll32x" | "vshufd" | "vpalignr" | "vunpacklo64" | "vunpackhi64"
  | "vaesenc256" | "vaesenclast256" | "vaesenc256m" | "vaesenclast256m" | "vclmul256"
  | "vload512" | "vstore512" | "vbcast32z" | "vbcast64z" | "vadd32z" | "vadd64z" | "vsub64z"
  | "vxorz" | "vandz" | "vorz" | "vandnz" | "vshufbz" | "vpermq"
  | "vsrl32z" | "vsll32z" | "vsrl64z" | "vsll64z" | "vmadd52lo" | "vmadd52hi"
  | "vaesencz" | "vaesenclastz" | "vclmulz"
  | "sha256rnds2" | "sha256rnds2m" | "sha256msg1" | "sha256msg2" | "sha256msg2m" => do
      let k (i : Nat) : CG Nat := do
        match ys[i]? with
        | some (.var v) => match f.consts.get? v.idx with
          | some n => if n < 16 then pure n else fail s!"{c}: vector register {n} out of range"
          | none => fail s!"{c}: argument {i} must be a literal"
        | _ => fail s!"{c}: argument {i} must be a literal"
      let memArg (i : Nat) : CG (Reg × Int) := do
        let (v, d) : Option VarId × Int := match ys[i]! with
          | .var a => match f.addrs.get? a.idx with
            | some (b, kk) => (some b, kk)
            | none => (some a, 0)
          | .erased => (none, 0)
        match v with
        | some b => match f.homes.get? b.idx with
          | some r => return (r, d)
          | none => do loadVar f rcx b; return (rcx, d)
        | none => fail s!"{c}: bad address"
      let tokI := ys.size - 1
      match op with
      | "vload" | "vload128" | "vbcast32" => do
          let r ← k 0; let (b, d) ← memArg 1
          asm (if op == "vbcast32" then vBcast32 r b d else vLoad (if op == "vload" then 1 else 0) r b d)
      | "vstore" | "vstore128" => do
          let r ← k 0; let (b, d) ← memArg 1
          asm (vStore (if op == "vstore" then 1 else 0) r b d)
      | "vadd32m" => do
          let r ← k 0; let a ← k 1; let (b, d) ← memArg 2
          asm (vRM 1 1 1 0xFE r a b d)
      | "vaesencm" | "vaesenclastm" | "vxor128m" => do
          let r ← k 0; let a ← k 1; let (b, d) ← memArg 2
          asm (match op with
            | "vaesencm" => vRM 2 1 0 0xDC r a b d
            | "vaesenclastm" => vRM 2 1 0 0xDD r a b d
            | _ => vRM 1 1 0 0xEF r a b d)
      | "vaesenc" | "vaesenclast" => do
          let r ← k 0; let a ← k 1; let b ← k 2
          asm (vRRR 2 1 0 (if op == "vaesenc" then 0xDC else 0xDD) r a b)
      | "vclmul" => do
          let r ← k 0; let a ← k 1; let b ← k 2
          let n ← match ys[3]! with
            | .var v => match f.consts.get? v.idx with | some n => pure n | none => fail s!"{c}: imm must be a literal"
            | _ => fail s!"{c}: imm must be a literal"
          asm (do vRRR 3 1 0 0x44 r a b; byte (n % 256))
      | "vsrl32" | "vsll32" | "vsrl64" | "vsll64" => do
          let r ← k 0; let a ← k 1
          let n ← match ys[2]! with
            | .var v => match f.consts.get? v.idx with | some n => pure n | none => fail s!"{c}: shift must be a literal"
            | _ => fail s!"{c}: shift must be a literal"
          let (opc, ext) := match op with
            | "vsrl32" => (0x72, 2) | "vsll32" => (0x72, 6) | "vsrl64" => (0x73, 2) | _ => (0x73, 6)
          asm (vShiftI opc ext r a n)
      | "vadd32x" | "vadd32xm" | "vshufbx" | "vsrl32x" | "vsll32x" | "vshufd" | "vpalignr" | "vunpacklo64" | "vunpackhi64"
      | "vaesenc256" | "vaesenclast256" | "vaesenc256m" | "vaesenclast256m" | "vclmul256"
      | "vload512" | "vstore512" | "vbcast32z" | "vbcast64z" | "vadd32z" | "vadd64z" | "vsub64z"
      | "vxorz" | "vandz" | "vorz" | "vandnz" | "vshufbz" | "vpermq"
      | "vsrl32z" | "vsll32z" | "vsrl64z" | "vsll64z" | "vmadd52lo" | "vmadd52hi"
      | "vaesencz" | "vaesenclastz" | "vclmulz"
      | "sha256rnds2" | "sha256rnds2m" | "sha256msg1" | "sha256msg2" | "sha256msg2m" => do
          lowerSimdNew f c op ys k memArg
      | _ => do
          let r ← k 0; let a ← k 1; let b ← k 2
          let (mm, opc) := match op with
            | "vadd32" => (1, 0xFE) | "vadd64" => (1, 0xD4) | "vxor" => (1, 0xEF) | "vand" => (1, 0xDB)
            | "vor" => (1, 0xEB) | "vandn" => (1, 0xDF) | _ => (2, 0x00)   -- vshufb
          asm (vRRR mm 1 1 opc r a b)
      argVar f ys tokI rax
      return true
  | "bswap32" => do argVar f ys 0 rax; asm (bswap32 rax); return true
  | "bswap64" => do argVar f ys 0 rax; asm (bswap64 rax); return true
  | "rotr32" | "rotr64" => do
      let w64 := op == "rotr64"
      argVar f ys 0 rax
      match (match ys[1]?.getD .erased with | .var v => f.consts.get? v.idx | _ => none) with
      | some n => asm (if w64 then rorI64 rax (n % 64) else rorI32 rax (n % 32))
      | none => do argVar f ys 1 rcx; asm (if w64 then rorCl64 rax else rorCl32 rax)
      return true
  | "mulHi" => do argVar f ys 0 rax; argVar f ys 1 rcx; asm (do mulR rcx; movRR rax rdx); return true
  | "strData" => do argVar f ys 0 rax; asm (addRI rax 32); return true
  | "strLen" => do argVar f ys 0 rax; asm (do loadQ rax rax 8; subRI rax 1); return true
  | "bytesPtr" | "bytesAlloc" => do
      let l ← funLabel (if op == "bytesPtr" then `LscRt.bytesPtr else `LscRt.bytesAlloc)
      for y in ys.reverse do (do loadArg f rax y; asm (push rax))
      asm (call l); asm (addRI rsp (8 * ys.size)); return true
  | "globals" => do let g := (← get).globalsLbl; asm (leaRip rax g); return true
  | "writeStr" => do   -- write(fd, s.data, s.size-1)
      emitSyscallWith f 1 #[argVar f ys 0 rax,
        do argVar f ys 1 rax; asm (addRI rax 32),
        do argVar f ys 1 rax; asm (do loadQ rax rax 8; subRI rax 1)]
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
      if ← lowerNat f c ys then return
      if ← lowerArray f c ys then return
      match (← read).get? c with
      | some (.fdecl ..) => callFn f c ys
      | some (.extern ..) => fail s!"extern `{c}` has no lsc lowering"
      | none =>
        -- Lean panics (`outOfBounds`, `panic*`) trap: lsc has no panic/default-value runtime yet
        let r := c.toString
        if (r.splitOn "outOfBounds").length > 1 || r.startsWith "panic" || r.startsWith "Lean.panic" then
          asm ud2
        else fail s!"unsupported callee `{c}` (not in this program, not a builtin)"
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
  | .pap c ys => do
      -- closure object (Lean layout): [hdr tag=245][fn ptr][arity | fixed<<16][fixed args...]
      let some d := (← read).get? c | fail s!"pap of unknown `{c}`"
      let ar := d.params.size
      let l ← funLabel c
      allocObj (24 + 8 * ys.size)
      asm do movRI rcx (1 ||| (245 <<< 56)); storeQ rax 0 rcx
      asm do leaRip rcx l; storeQ rax 8 rcx
      asm do movRI rcx (ar ||| (ys.size <<< 16)); storeQ rax 16 rcx
      for j in [0:ys.size] do
        loadArg f rcx ys[j]!; asm (storeQ rax (24 + 8 * j) rcx)
  | .ap x ys => do
      -- apply(clo, n, a0..a(n-1)) : backend-emitted generic apply (under/exact/over-application)
      let l ← funLabel applyName
      pushArgs f ys
      asm (do movRI rax ys.size; push rax)
      loadVar f rax x; asm (push rax)
      asm (call l); asm (addRI rsp (8 * (ys.size + 2)))

/-- Parallel move `dsts := ys`. Moves whose destination is not read by any pending move are
    emitted directly (reg/stack → reg/stack via rax); if only a cycle remains, the rest goes
    through the stack. -/
def parallelAssign (f : FnCtx) (dsts : Array Param) (ys : Array Arg) : CG Unit := do
  -- a "location" is a register home or a stack slot; compare by key
  let key (v : VarId) : Int := match f.homes.get? v.idx with
    | some r => (r : Int) + 1000
    | none => loc f v
  let mut pend : Array (VarId × Arg) := #[]
  for i in [0:dsts.size] do
    let d := dsts[i]!.x
    match ys[i]! with
    | .var s => if key s != key d then pend := pend.push (d, .var s)
    | a => pend := pend.push (d, a)
  let mut progress := true
  while progress && pend.size > 0 do
    progress := false
    let mut i := 0
    while i < pend.size do
      let (d, a) := pend[i]!
      let readByOthers := pend.zipIdx.any fun ((_, a2), j) =>
        j != i && match a2 with | .var s2 => key s2 == key d | _ => false
      if !readByOthers then
        loadArg f rax a; storeVar f d
        pend := pend.eraseIdx! i
        progress := true
      else i := i + 1
  -- cycles: fall back to the stack
  for (_, a) in pend do loadArg f rax a; asm (push rax)
  for (d, _) in pend.reverse do asm (pop rax); storeVar f d

def epilogueF (f : FnCtx) : AsmM Unit := do
  for r in f.saved do loadQ r rbp (f.saveBase - 8 * (r : Int))
  movRR rsp rbp; pop rbp; ret

partial def emitBody (f : FnCtx) : FnBody → CG Unit
  | .vdecl x ty (.fap c ys) (.ret (.var r)) =>
    if c == f.name && r == x && ys.size == f.params.size then do
      parallelAssign f f.params ys; asm (jmp f.bodyLbl)
    else do
      lowerExpr f ty (.fap c ys); storeVar f x; asm (epilogueF f)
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
  | .ret a => do loadArg f rax a; asm (epilogueF f)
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

partial def hasSyscall : FnBody → Bool
  | .vdecl _ _ (.fap c _) b =>
    [`LSC.syscall6, `LSC.futexWait, `LSC.futexWake, `LSC.writeStr].contains c || hasSyscall b
  | .vdecl _ _ _ b => hasSyscall b
  | .jdecl _ _ v b => hasSyscall v || hasSyscall b
  | .case _ _ _ alts => alts.any (fun a => hasSyscall a.body)
  | .ret _ | .jmp .. | .unreachable => false
  | b => hasSyscall b.body

/-- Generic closure application, emitted by the backend (the analogue of lean_apply_n).
    Stack: [rbp+16]=closure, [rbp+24]=n, [rbp+32+8i]=arg i. Uses rbx r12-r15 (saved). -/
def emitApply : CG Unit := do
  let l ← funLabel applyName
  let al ← funLabel `LscRt.alloc
  let under ← asm newLabel; let fin ← asm newLabel
  asm do
    bind l; push rbp; movRR rbp rsp
    push rbx; push 12; push 13; push 14; push 15
    loadQ rbx rbp 16; loadQ 12 rbp 24
    loadQ rax rbx 16; movRR 13 rax; andRI 13 0xffff          -- r13 = arity
    movRR 14 rax; shrI 14 16; andRI 14 0xffff                 -- r14 = fixed
    movRR rcx 14; addRR rcx 12; cmpRR rcx 13; jcc ccB under   -- fixed+n < arity
    -- saturated / over: k = arity - fixed args from the call site
    movRR 15 13; subRR 15 14
    let l1 ← newLabel; let d1 ← newLabel
    movRR rcx 15
    bind l1; testRR rcx rcx; jcc ccE d1; subRI rcx 1
    movRR rax rcx; shlI rax 3; addRR rax rbp; loadQ rax rax 32; push rax; jmp l1
    bind d1
    let l2 ← newLabel; let d2 ← newLabel
    movRR rcx 14
    bind l2; testRR rcx rcx; jcc ccE d2; subRI rcx 1
    movRR rax rcx; shlI rax 3; addRR rax rbx; loadQ rax rax 24; push rax; jmp l2
    bind d2
    loadQ rax rbx 8; callR rax
    movRR rcx 13; shlI rcx 3; addRR rsp rcx
    cmpRR 12 15; jcc ccE fin
    -- over-application: apply(result, n-k, a[k..n))
    movRR rbx rax
    let l3 ← newLabel; let d3 ← newLabel
    movRR rcx 12
    bind l3; cmpRR rcx 15; jcc ccE d3; subRI rcx 1
    movRR rax rcx; shlI rax 3; addRR rax rbp; loadQ rax rax 32; push rax; jmp l3
    bind d3
    movRR rax 12; subRR rax 15; push rax; push rbx; call l
    movRR rcx 12; subRR rcx 15; addRI rcx 2; shlI rcx 3; addRR rsp rcx
    jmp fin
    bind under
  -- under-application: new closure with fixed+n args
  asm do
    movRR rax 14; addRR rax 12; shlI rax 3; addRI rax 24; push rax; call al; addRI rsp 8
    movRR 15 rax
    movRI rcx (1 ||| (245 <<< 56)); storeQ 15 0 rcx
    loadQ rcx rbx 8; storeQ 15 8 rcx
    movRR rcx 14; addRR rcx 12; shlI rcx 16; orRR rcx 13; storeQ 15 16 rcx
    let l4 ← newLabel; let d4 ← newLabel
    movRI rcx 0
    bind l4; cmpRR rcx 14; jcc ccE d4
    movRR rax rcx; shlI rax 3; movRR rdx rax; addRR rax rbx; loadQ rax rax 24
    addRR rdx 15; storeQ rdx 24 rax; addRI rcx 1; jmp l4
    bind d4
    let l5 ← newLabel; let d5 ← newLabel
    movRI rcx 0
    bind l5; cmpRR rcx 12; jcc ccE d5
    movRR rax rcx; shlI rax 3; addRR rax rbp; loadQ rax rax 32
    movRR rdx rcx; addRR rdx 14; shlI rdx 3; addRR rdx 15; storeQ rdx 24 rax
    addRI rcx 1; jmp l5
    bind d5
    movRR rax 15
    bind fin
    pop 15; pop 14; pop 13; pop 12; pop rbx; pop rbp; ret

def emitFn (n : Name) : CG Unit := do
  if n == applyName then emitApply; return
  let some d := (← read).get? n | fail s!"unsupported callee `{n}` (no IR in this program)"
  let .fdecl _ xs _ body _ := d | fail s!"`{n}` is extern without lowering"
  let l ← funLabel n
  let bl ← asm newLabel
  let homes := if (← get).useRA then Lsc.RA.allocate n xs body else {}
  let used0 := Lsc.RA.allocatable.filter (fun r => homes.toList.any (·.2 == r))
  -- syscall argument setup overwrites rdi rsi r8 r9 r10: those are callee-saved in our ABI,
  -- so a function containing a syscall must preserve them for its caller too.
  -- (syscall sites save/restore every allocatable register the syscall ABI overwrites, so a
  --  function only needs to preserve the registers it allocates)
  let saveSet := used0
  let mv := maxVarBody body + xs.foldl (fun m p => max m p.x.idx) 0 + 1
  let saveBase : Int := -8 * (mv : Int)            -- slots for r = 0..15 below var slots
  let sysBase : Int := saveBase - 8 * 16
  let frame := ((mv + 34) * 8 + 15) / 16 * 16
  let (consts, addrs) := Lsc.RA.scanDefs body
  let f : FnCtx := { name := n, params := xs, bodyLbl := bl, homes, used := used0, saved := saveSet, saveBase, sysBase, consts, addrs }
  asm do bind l; push rbp; movRR rbp rsp; subRI rsp frame
  for r in saveSet do asm (storeQ rbp (saveBase - 8 * (r : Int)) r)
  for k in [0:xs.size] do
    if let some r := homes.get? xs[k]!.x.idx then asm (loadQ r rbp (16 + 8 * (k : Int)))
  asm (bind bl)
  emitBody f body

def leStr (n w : Nat) : List UInt8 := (List.range w).map fun i => ((n >>> (8*i)) % 256).toUInt8

/-- Returns (text image, symbols). The image is followed by a page-aligned RW bss of `globalsSize`. -/
def compileProgram (decls : Array Decl) (hdr : Nat) (useRA : Bool := true) : Except String (ByteArray × Array (Nat × Name)) := do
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
    -- RW data segment starts on a fresh page (file offset ≡ vaddr mod 4096); globals are bss.
    asm do
      while ((← pos) + hdr) % 4096 != 0 do byte 0
      bind g
  let (_, s) ← (prog.run m).run { useRA }
  let img ← X64.resolve s.asm
  let syms := s.funLabels.toArray.filterMap fun (n, l) => (s.asm.labels.get? l).map (·, n)
  return (img, syms.qsort (·.1 < ·.1))

end Lsc.CG
