import LeanSVM

/-!
# sBPF v3, as a definition proofs can use

The instructions of a deployed program, run as leanClient's execution model runs them (`Solana.Sbpf`, checked
against Agave on all 47,071 shared conformance fixtures), written as a total function so that Lean's kernel can
reason about it. It covers what sBPF v3 programs use: arithmetic in 64 and 32 bits, loads and stores, jumps
(64- and 32-bit compares), constants, calls within the program, system calls by hash, and exit.

It is the model's run of a program that finishes, without its meter and without its memory faults: memory here
is every address, and a run is given a number of steps. Whenever the model runs a program to its end without a
fault, this runs it to the same end (checked case by case: `SpecImage.lean`); a statement about every run here
is therefore about every run the model, and so Agave, completes. The system calls are lean-svm's own definitions
(`sysMemcpy`, `sysSha256`, `sysInvokeSignedC`, …), the ones its Lean source is run with: a program's calls to
other programs are answered by the same `cpiHandler` on both sides.
-/

namespace Spec

open LeanSVM

/-- A program: its instruction words, its constants (at address 0), and where it starts. -/
structure Prog where
  code : Array UInt64
  ro : ByteArray
  entry : Nat

/-- Saved by a call within the program: r6..r9, r10 and where to return. -/
structure Frame where
  r6 : UInt64
  r7 : UInt64
  r8 : UInt64
  r9 : UInt64
  r10 : UInt64
  ret : Nat

structure Mach where
  reg : Nat → UInt64
  pc : Nat
  frames : List Frame
  /-- memory, the clock, and the handler for calls to other programs: as lean-svm's source sees them -/
  env : SvmState

inductive Out where
  | running (m : Mach)
  | exit (r0 : UInt64) (env : SvmState)
  | fault (pc : Nat)

def sext32 (x : UInt64) : UInt64 := ((x &&& 0xFFFFFFFF) ^^^ 0x80000000) - 0x80000000
def sext16 (x : UInt64) : UInt64 := ((x &&& 0xFFFF) ^^^ 0x8000) - 0x8000

def arsh (a n : UInt64) : UInt64 :=
  if n == 0 then a
  else if a &&& 0x8000000000000000 != 0 then (a >>> n) ||| (0xFFFFFFFFFFFFFFFF <<< (64 - n))
  else a >>> n

def alu64 (op a b : UInt64) : UInt64 :=
  if op == 0x00 then a + b
  else if op == 0x10 then a - b
  else if op == 0x20 then a * b
  else if op == 0x30 then a / b
  else if op == 0x40 then a ||| b
  else if op == 0x50 then a &&& b
  else if op == 0x60 then a <<< (b &&& 63)
  else if op == 0x70 then a >>> (b &&& 63)
  else if op == 0x80 then 0 - a
  else if op == 0x90 then a % b
  else if op == 0xa0 then a ^^^ b
  else if op == 0xb0 then b
  else arsh a (b &&& 63)

def alu32 (op a b : UInt64) : UInt64 :=
  let x := a &&& 0xFFFFFFFF
  let y := b &&& 0xFFFFFFFF
  if op == 0x00 then sext32 ((x + y) &&& 0xFFFFFFFF)
  else if op == 0x10 then sext32 ((x - y) &&& 0xFFFFFFFF)
  else if op == 0x20 then sext32 ((x * y) &&& 0xFFFFFFFF)
  else if op == 0x30 then x / y
  else if op == 0x40 then x ||| y
  else if op == 0x50 then x &&& y
  else if op == 0x60 then (x <<< (y &&& 31)) &&& 0xFFFFFFFF
  else if op == 0x70 then x >>> (y &&& 31)
  else if op == 0x80 then (0 - x) &&& 0xFFFFFFFF
  else if op == 0x90 then x % y
  else if op == 0xa0 then x ^^^ y
  else if op == 0xb0 then y
  else arsh (sext32 x) (y &&& 31) &&& 0xFFFFFFFF

def slt (a b : UInt64) : Bool := (a ^^^ 0x8000000000000000) < (b ^^^ 0x8000000000000000)

def jumpTaken (op a b : UInt64) : Bool :=
  if op == 0x10 then a == b
  else if op == 0x20 then a > b
  else if op == 0x30 then a >= b
  else if op == 0x40 then a &&& b != 0
  else if op == 0x50 then a != b
  else if op == 0x60 then slt b a
  else if op == 0x70 then !(slt a b)
  else if op == 0xa0 then a < b
  else if op == 0xb0 then a <= b
  else if op == 0xc0 then slt a b
  else !(slt b a)

def load (s : SvmState) (a : UInt64) (size : Nat) : UInt64 :=
  if size == 1 then (s.readU8 a).toUInt64
  else if size == 2 then (s.readU16 a).toUInt64
  else if size == 4 then (s.readU32 a).toUInt64
  else s.readU64 a

def store (s : SvmState) (a : UInt64) (size : Nat) (v : UInt64) : SvmState :=
  if size == 1 then s.writeU8 a v.toUInt8
  else if size == 2 then s.writeU16 a v.toUInt16
  else if size == 4 then s.writeU32 a v.toUInt32
  else s.writeU64 a v

def set (r : Nat → UInt64) (d : Nat) (v : UInt64) : Nat → UInt64 := fun i => if i == d then v else r i

/-- The system calls lean-svm programs make, by the murmur3 hash of their names. Logging changes nothing
compared here and returns 0. -/
def syscall (h : UInt64) (r : Nat → UInt64) (s : SvmState) : Option (UInt64 × SvmState) :=
  let done : SvmStep UInt64 → Option (UInt64 × SvmState)
    | .ok v s' => some (v, s')
    | .err _ _ => none
  if h == 0x207559bd then some (0, s)                                -- sol_log_
  else if h == 0x5c2a3178 then some (0, s)                           -- sol_log_64_
  else if h == 0x52ba5096 then some (0, s)                           -- sol_log_compute_units_
  else if h == 0x7ef088ca then some (0, s)                           -- sol_log_pubkey
  else if h == 0x717cc4a3 then                                       -- sol_memcpy_
    match sysMemcpy (r 1) (r 2) (r 3) s with | .ok _ s' => some (0, s') | .err _ _ => none
  else if h == 0x3770fb22 then                                       -- sol_memset_
    match sysMemset (r 1) (r 2) (r 3) s with | .ok _ s' => some (0, s') | .err _ _ => none
  else if h == 0x5fdcde31 then                                       -- sol_memcmp_
    match sysMemcmp (r 1) (r 2) (r 3) (r 4) s with | .ok _ s' => some (0, s') | .err _ _ => none
  else if h == 0x11f49d86 then done (sysSha256 (r 1) (r 2) (r 3) s)  -- sol_sha256
  else if h == 0xd56b5fe9 then done (sysGetClock (r 1) s)            -- sol_get_clock_sysvar
  else if h == 0xa22b9c85 then done (sysInvokeSignedC (r 1) (r 2) (r 3) (r 4) (r 5) s)  -- sol_invoke_signed_c
  else none

/-- An operand: a register or a constant. -/
inductive Src where
  | reg (r : Nat)
  | imm (v : UInt64)
  deriving DecidableEq

/-- An instruction, decoded; jump and call targets are instruction indices. -/
inductive Insn where
  /-- `op` is the opcode's high nibble; 64-bit when `wide` -/
  | alu (wide : Bool) (op : UInt64) (dst : Nat) (src : Src)
  /-- compares 64 bits when `wide`, the low 32 (signed or not, as `op` says) otherwise -/
  | jmp (wide : Bool) (op : UInt64) (dst : Nat) (src : Src) (target : Nat)
  | ja (target : Nat)
  | lddw (dst : Nat) (v : UInt64)
  | load (size : Nat) (dst src : Nat) (off : UInt64)
  | store (size : Nat) (dst : Nat) (v : Src) (off : UInt64)
  | call (target : Nat)
  | syscall (hash : UInt64)
  | exit
  | bad
  deriving DecidableEq

/-- The instruction at `pc`, as leanClient's model decodes it for sBPF v3. -/
def decode (code : Array UInt64) (pc : Nat) : Insn :=
  let word := code.getD pc 0
  let opc := word &&& 0xFF
  let dst := ((word >>> 8) &&& 15).toNat
  let src := ((word >>> 12) &&& 15).toNat
  let off := sext16 ((word >>> 16) &&& 0xFFFF)
  let imm32 := word >>> 32
  let imm := sext32 imm32
  let cls := opc &&& 7
  let op := opc &&& 0xf0
  let b : Src := if opc &&& 8 != 0 then .reg src else .imm imm
  let target := ((pc + 1).toUInt64 + off).toNat
  if pc ≥ code.size || dst > 10 || src > 10 then .bad
  else if cls == 6 then
    if op == 0 || op == 0x80 || op == 0x90 || op > 0xd0 then .bad else .jmp false op dst b target
  else if cls == 7 || cls == 4 then
    if opc == 0xdc || opc == 0xd4 || op > 0xc0 then .bad else .alu (cls == 7) op dst b
  else if cls == 5 then
    if opc == 0x05 then .ja target
    else if opc == 0x95 then .exit
    else if opc == 0x85 && src == 1 then .call ((pc + 1).toUInt64 + imm).toNat
    else if opc == 0x85 && src == 0 then .syscall imm32
    else if op == 0 || op == 0x80 || op == 0x90 || op > 0xd0 then .bad
    else .jmp true op dst b target
  else if opc == 0x18 then .lddw dst (imm32 ||| ((code.getD (pc + 1) 0 >>> 32) <<< 32))
  else if cls == 1 || cls == 2 || cls == 3 then
    let width := opc &&& 0x18
    let size := if width == 0x18 then 8 else if width == 0x00 then 4 else if width == 0x08 then 2 else 1
    if opc &&& 0xe0 != 0x60 then .bad
    else if cls == 1 then .load size dst src off
    else .store size dst (if cls == 2 then .imm imm else .reg src) off
  else .bad

/-- Every instruction of a program, decoded. -/
def Prog.insns (p : Prog) : Array Insn := ((List.range p.code.size).map (decode p.code)).toArray

def Src.get (r : Nat → UInt64) : Src → UInt64
  | .reg i => r i
  | .imm v => v

/-- One instruction, of the decoded program `is`. -/
def step (is : Array Insn) (m : Mach) : Out :=
  let r := m.reg
  let next := m.pc + 1
  let go (reg : Nat → UInt64) (pc : Nat) (env : SvmState) : Out := .running { m with reg, pc, env }
  match is.getD m.pc .bad with
  | .alu wide op dst src =>
    let b := src.get r
    if (op == 0x30 || op == 0x90) && (if wide then b == 0 else b &&& 0xFFFFFFFF == 0) then .fault m.pc
    else go (set r dst (if wide then alu64 op (r dst) b else alu32 op (r dst) b)) next m.env
  | .jmp wide op dst src target =>
    let b := src.get r
    let taken := if wide then jumpTaken op (r dst) b
      else
        let signed := op == 0x60 || op == 0x70 || op == 0xc0 || op == 0xd0
        jumpTaken op (if signed then sext32 (r dst) else r dst &&& 0xFFFFFFFF) (if signed then sext32 b else b &&& 0xFFFFFFFF)
    go r (if taken then target else next) m.env
  | .ja target => go r target m.env
  | .lddw dst v => go (set r dst v) (m.pc + 2) m.env
  | .load size dst src off => go (set r dst (load m.env (r src + off) size)) next m.env
  | .store size dst v off => go r next (store m.env (r dst + off) size (v.get r))
  | .call target =>
    if m.frames.length + 1 ≥ 64 then .fault m.pc
    else .running { m with reg := set r 10 (r 10 + 4096), pc := target,
                           frames := ⟨r 6, r 7, r 8, r 9, r 10, next⟩ :: m.frames }
  | .syscall h =>
    match syscall h r m.env with
    | some (v, env) => go (set r 0 v) next env
    | none => .fault m.pc
  | .exit =>
    match m.frames with
    | [] => .exit (r 0) m.env
    | f :: fs => .running { m with reg := set (set (set (set (set r 6 f.r6) 7 f.r7) 8 f.r8) 9 f.r9) 10 f.r10,
                                   pc := f.ret, frames := fs }
  | .bad => .fault m.pc

/-- At most `fuel` instructions. `none`: not finished. -/
def runI (is : Array Insn) : Nat → Mach → Option Out
  | 0, _ => none
  | fuel + 1, m => match step is m with
    | .running m' => runI is fuel m'
    | o => some o

/-- The program run: its instructions decoded, then carried out, at most `fuel` of them. -/
def run (p : Prog) (fuel : Nat) (m : Mach) : Option Out := runI p.insns fuel m

/-- The machine as a program starts: r1 at its input (0x400000000), r10 at the top of its first stack frame. -/
def start (p : Prog) (env : SvmState) : Mach :=
  { reg := set (set (fun _ => 0) 1 0x400000000) 10 (0x200000000 + 4096), pc := p.entry, frames := [], env }

/-- A v3 program file: its instructions, constants and entry (as leanClient's `loadStrict` reads it; the
headers are taken as given, the model having checked them when the program was deployed). -/
def u64 (b : ByteArray) (o : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:8] do v := v ||| ((b.get! (o + i)).toUInt64 <<< (8 * i).toUInt64)
  return v

def u32 (b : ByteArray) (o : Nat) : UInt64 := u64 b o &&& 0xFFFFFFFF

def ofElf (elf : ByteArray) : Prog :=
  let headers := (u64 elf 56 &&& 0xFFFF).toNat
  let constants := u32 elf (64 + 4) == 4 && headers ≥ 2
  let codeHeader := if constants then 64 + 56 else 64
  let textOff := (u64 elf (codeHeader + 8)).toNat
  let count := (u64 elf (codeHeader + 32)).toNat / 8
  let roOff := if constants then (u64 elf (64 + 8)).toNat else 0
  let roSize := if constants then (u64 elf (64 + 32)).toNat else 0
  { code := (List.range count).toArray.map (fun i => u64 elf (textOff + 8 * i)),
    ro := elf.extract roOff (roOff + roSize),
    entry := ((u64 elf 24 - 0x100000000) / 8).toNat }

end Spec
