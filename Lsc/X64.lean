/-
  Minimal x86-64 assembler, written in Lean.
  One flat byte buffer; labels are Nat ids resolved by rel32 fixups at the end.
-/
import Std.Data.HashMap
namespace Lsc.X64

abbrev Reg := Nat
def rax : Reg := 0
def rcx : Reg := 1
def rdx : Reg := 2
def rbx : Reg := 3
def rsp : Reg := 4
def rbp : Reg := 5
def rsi : Reg := 6
def rdi : Reg := 7
def r8  : Reg := 8
def r9  : Reg := 9
def r10 : Reg := 10
def r11 : Reg := 11

structure AsmState where
  code   : ByteArray := ByteArray.empty
  nextLabel : Nat := 0
  labels : Std.HashMap Nat Nat := {}
  /-- (position of rel32 field, target label) ; rel computed from end of field -/
  fixups : Array (Nat × Nat) := #[]
  /-- (code position, var id): rax is known to hold that var exactly at this position -/
  raxHolds : Option (Nat × Nat) := none
  /-- position of the most recent `bind` (a jump target: nothing is known about rax there) -/
  lastBind : Option Nat := none
  /-- (end position, label) of a `jmp label` that is the last instruction emitted -/
  lastJmp : Option (Nat × Nat) := none

abbrev AsmM := StateT AsmState (Except String)

def byte (b : Nat) : AsmM Unit := modify fun s => { s with code := s.code.push b.toUInt8 }
def bytes (bs : List Nat) : AsmM Unit := bs.forM byte
def le32 (v : Int) : AsmM Unit := do
  let u : Nat := (if v < 0 then v + 4294967296 else v).toNat
  for i in [0:4] do byte ((u >>> (8*i)) % 256)
def le64 (u : Nat) : AsmM Unit := do
  for i in [0:8] do byte ((u >>> (8*i)) % 256)
def pos : AsmM Nat := return (← get).code.size

def newLabel : AsmM Nat := modifyGet fun s => (s.nextLabel, { s with nextLabel := s.nextLabel + 1 })
/-- Bind label `l` here. If the instruction just emitted is `jmp l` (a jump to the very next
    instruction) and no label is bound after it, that jmp is deleted first: falling through is
    the same control flow. (Labels bound at the jmp itself then land on `l`'s code, which is
    exactly where the jmp sent them.) -/
def bind (l : Nat) : AsmM Unit := do
  let s ← get
  let p := s.code.size
  if s.lastJmp == some (p, l) && s.lastBind != some p && s.fixups.back? == some (p - 4, l) then
    set { s with code := s.code.extract 0 (p - 5), fixups := s.fixups.pop, lastJmp := none }
  let p ← pos
  modify fun s => { s with labels := s.labels.insert l p, lastBind := some p }
def rel32To (l : Nat) : AsmM Unit := do
  let p ← pos
  modify fun s => { s with fixups := s.fixups.push (p, l) }
  le32 0

def rex (w : Bool) (r x b : Nat) : Nat :=
  0x40 ||| (if w then 8 else 0) ||| ((r >>> 3) <<< 2) ||| ((x >>> 3) <<< 1) ||| (b >>> 3)
/-- REX for a non-64-bit operation: omitted when no register is r8..r15 (a bare 0x40 is a no-op
    there). Not for byte-register operands, where 0x40 selects sil/dil instead of dh/bh. -/
def rexOpt (r x b : Nat) : List Nat := if r < 8 && x < 8 && b < 8 then [] else [rex false r x b]
def modrm (md reg rm : Nat) : Nat := (md <<< 6) ||| ((reg % 8) <<< 3) ||| (rm % 8)

/-- [base + disp32] memory operand with `reg` field (always disp32: EVEX needs this, because
    EVEX's disp8 is scaled by the operand size, disp8*N). -/
def memOp32 (reg base : Nat) (disp : Int) : AsmM Unit := do
  byte (modrm 2 reg base)
  if base % 8 == 4 then byte 0x24
  le32 disp
/-- [base + disp] memory operand: disp8 (mod=01) when -128 ≤ disp ≤ 127, else disp32 (mod=10).
    Same effective address either way; legacy and VEX encodings only. -/
def memOp (reg base : Nat) (disp : Int) : AsmM Unit := do
  if -128 ≤ disp && disp ≤ 127 then
    byte (modrm 1 reg base)
    if base % 8 == 4 then byte 0x24
    byte (if disp < 0 then (disp + 256).toNat else disp.toNat)
  else memOp32 reg base disp

-- 64-bit moves
def movRR (dst src : Reg) : AsmM Unit := bytes [rex true src 0 dst, 0x89, modrm 3 src dst]
/-- rd := imm. imm < 2^32 uses `mov r32, imm32` (zero-extends to 64 bits, same result, no flags
    touched, like movabs); larger values use the 10-byte `movabs r64, imm64`. -/
def movRI (dst : Reg) (imm : Nat) : AsmM Unit := do
  let v : Nat := imm % 2^64
  if v < 2^32 then
    if dst ≥ 8 then byte 0x41
    byte (0xB8 + dst % 8); le32 (v : Int)
  else
    bytes [rex true 0 0 dst, 0xB8 + dst % 8]; le64 v
def loadQ (dst base : Reg) (d : Int) : AsmM Unit := do bytes [rex true dst 0 base, 0x8B]; memOp dst base d
def storeQ (base : Reg) (d : Int) (src : Reg) : AsmM Unit := do bytes [rex true src 0 base, 0x89]; memOp src base d
def load32 (dst base : Reg) (d : Int) : AsmM Unit := do bytes (rexOpt dst 0 base ++ [0x8B]); memOp dst base d
/-- movzx r32, m16 / m8: the 32-bit write zero-extends to 64 bits, so no REX.W is needed. -/
def load16 (dst base : Reg) (d : Int) : AsmM Unit := do bytes (rexOpt dst 0 base ++ [0x0F, 0xB7]); memOp dst base d
def load8  (dst base : Reg) (d : Int) : AsmM Unit := do bytes (rexOpt dst 0 base ++ [0x0F, 0xB6]); memOp dst base d
def store32 (base : Reg) (d : Int) (src : Reg) : AsmM Unit := do bytes (rexOpt src 0 base ++ [0x89]); memOp src base d
def store16 (base : Reg) (d : Int) (src : Reg) : AsmM Unit := do bytes ([0x66] ++ rexOpt src 0 base ++ [0x89]); memOp src base d
def store8  (base : Reg) (d : Int) (src : Reg) : AsmM Unit := do bytes [rex false src 0 base, 0x88]; memOp src base d

-- ALU reg,reg (dst := dst op src)
def alu (opc : Nat) (dst src : Reg) : AsmM Unit := bytes [rex true src 0 dst, opc, modrm 3 src dst]
def addRR := alu 0x01
def orRR  := alu 0x09
def andRR := alu 0x21
def subRR := alu 0x29
def xorRR := alu 0x31
def cmpRR := alu 0x39
def testRR := alu 0x85
/-- ALU r64, [base+d] (dst := dst op mem): the `op r64, r/m64` forms (opcode = reg-form + 2). -/
def aluRM (opc : Nat) (dst base : Reg) (d : Int) : AsmM Unit := do bytes [rex true dst 0 base, opc]; memOp dst base d
def addRM := aluRM 0x03
def orRM  := aluRM 0x0B
def andRM := aluRM 0x23
def subRM := aluRM 0x2B
def xorRM := aluRM 0x33
def cmpRM := aluRM 0x3B
def imulRM (dst base : Reg) (d : Int) : AsmM Unit := do bytes [rex true dst 0 base, 0x0F, 0xAF]; memOp dst base d
def imulRR (dst src : Reg) : AsmM Unit := bytes [rex true dst 0 src, 0x0F, 0xAF, modrm 3 dst src]
def shiftCl (ext : Nat) (dst : Reg) : AsmM Unit := bytes [rex true 0 0 dst, 0xD3, modrm 3 ext dst]
def shlCl := shiftCl 4
def shrCl := shiftCl 5
def unary (ext : Nat) (dst : Reg) : AsmM Unit := bytes [rex true 0 0 dst, 0xF7, modrm 3 ext dst]
def notR := unary 2
def negR := unary 3
def divR := unary 6   -- unsigned rdx:rax / r
def shlI (dst : Reg) (n : Nat) : AsmM Unit := bytes [rex true 0 0 dst, 0xC1, modrm 3 4 dst, n]
def shrI (dst : Reg) (n : Nat) : AsmM Unit := bytes [rex true 0 0 dst, 0xC1, modrm 3 5 dst, n]
/-- ALU r64, imm: `83 /ext ib` (imm8, sign-extended) when -128 ≤ imm ≤ 127, else `81 /ext id`.
    The sign-extended operand is the same 64-bit value either way. -/
def aluRI (ext : Nat) (dst : Reg) (imm : Int) : AsmM Unit := do
  if -128 ≤ imm && imm ≤ 127 then
    bytes [rex true 0 0 dst, 0x83, modrm 3 ext dst, (if imm < 0 then (imm + 256).toNat else imm.toNat)]
  else
    bytes [rex true 0 0 dst, 0x81, modrm 3 ext dst]; le32 imm
def addRI := aluRI 0
def orRI  := aluRI 1
def andRI := aluRI 4
def subRI := aluRI 5
def xorRI := aluRI 6
/-- cmp r, 0 is emitted as test r, r: same ZF/SF/PF/CF(=0)/OF(=0); only AF (never read) differs. -/
def cmpRI (dst : Reg) (imm : Int) : AsmM Unit :=
  if imm == 0 then bytes [rex true dst 0 dst, 0x85, modrm 3 dst dst] else aluRI 7 dst imm
/-- zero-extend low `w` bits of rax in place (movzx eax, al/ax: a 32-bit write zero-extends
    to 64 bits, so REX.W is unnecessary) -/
def truncRax (w : Nat) : AsmM Unit :=
  match w with
  | 8  => bytes [0x0F, 0xB6, 0xC0]
  | 16 => bytes [0x0F, 0xB7, 0xC0]
  | 32 => bytes [0x89, 0xC0]
  | _  => pure ()

-- condition codes
def ccE := 4
def ccNE := 5
def ccB := 2
def ccBE := 6
/-- rax := (flags cc) ? 1 : 0 -/
def setccRax (cc : Nat) : AsmM Unit := bytes [0x0F, 0x90 + cc, 0xC0, 0x0F, 0xB6, 0xC0]
def jcc (cc : Nat) (l : Nat) : AsmM Unit := do bytes [0x0F, 0x80 + cc]; rel32To l
def jmp (l : Nat) : AsmM Unit := do
  byte 0xE9; rel32To l
  modify fun s => { s with lastJmp := some (s.code.size, l) }
def call (l : Nat) : AsmM Unit := do byte 0xE8; rel32To l
def ret : AsmM Unit := byte 0xC3
/-- call *r -/
def callR (r : Reg) : AsmM Unit := bytes (rexOpt 0 0 r ++ [0xFF, modrm 3 2 r])
def rorI32 (dst : Reg) (n : Nat) : AsmM Unit := bytes (rexOpt 0 0 dst ++ [0xC1, modrm 3 1 dst, n])
def rorI64 (dst : Reg) (n : Nat) : AsmM Unit := bytes [rex true 0 0 dst, 0xC1, modrm 3 1 dst, n]
def rorCl32 (dst : Reg) : AsmM Unit := bytes (rexOpt 0 0 dst ++ [0xD3, modrm 3 1 dst])
def rorCl64 (dst : Reg) : AsmM Unit := bytes [rex true 0 0 dst, 0xD3, modrm 3 1 dst]
def bswap32 (r : Reg) : AsmM Unit := bytes (rexOpt 0 0 r ++ [0x0F, 0xC8 + r % 8])
def bswap64 (r : Reg) : AsmM Unit := bytes [rex true 0 0 r, 0x0F, 0xC8 + r % 8]
/-- 3-byte VEX prefix + opcode. `r` = ModRM.reg (dst or opcode ext), `b` = ModRM.rm / base,
    `v` = VEX.vvvv source, `mm` 1=0F 2=0F38 3=0F3A, `pp` 0=none 1=66 2=F3 3=F2, `l` 0=128 1=256. -/
def vexOp (r b v mm pp l : Nat) (w : Bool) (opc : Nat) : AsmM Unit :=
  bytes [0xC4,
    (if r ≥ 8 then 0 else 0x80) ||| 0x40 ||| (if b ≥ 8 then 0 else 0x20) ||| mm,
    (if w then 0x80 else 0) ||| ((15 - v % 16) <<< 3) ||| (l <<< 2) ||| pp,
    opc]
/-- VEX reg,reg,reg form: dst := op(src1 = vvvv, src2 = rm) -/
def vRRR (mm pp l opc dst s1 s2 : Nat) : AsmM Unit := do
  vexOp dst s2 s1 mm pp l false opc; byte (modrm 3 dst s2)
/-- VEX reg, [base+disp] form (vvvv = s1) -/
def vRM (mm pp l opc dst s1 base : Nat) (d : Int) : AsmM Unit := do
  vexOp dst base s1 mm pp l false opc; memOp dst base d
/-- vmovdqu ymm/xmm, [base+d] -/
def vLoad (l dst base : Nat) (d : Int) : AsmM Unit := vRM 1 2 l 0x6F dst 0 base d
/-- vmovdqu [base+d], ymm/xmm -/
def vStore (l src base : Nat) (d : Int) : AsmM Unit := vRM 1 2 l 0x7F src 0 base d
/-- vpbroadcastd ymm, [base+d] -/
def vBcast32 (dst base : Nat) (d : Int) : AsmM Unit := vRM 2 1 1 0x58 dst 0 base d
/-- shift by immediate: VEX.vvvv = dst, rm = src, reg = opcode extension -/
def vShiftI (opc ext dst src n : Nat) : AsmM Unit := do
  vexOp ext src dst 1 1 1 false opc; byte (modrm 3 ext src); byte n

/-- unsigned rdx:rax := rax * r -/
def mulR (r : Reg) : AsmM Unit := bytes [rex true 0 0 r, 0xF7, modrm 3 4 r]
def pushPop (opc : Nat) (r : Reg) : AsmM Unit := do
  if r ≥ 8 then byte 0x41
  byte (opc + r % 8)
def push (r : Reg) : AsmM Unit := pushPop 0x50 r
def pop (r : Reg) : AsmM Unit := pushPop 0x58 r
/-- lea r, [rip + label] -/
def leaRip (r : Reg) (l : Nat) : AsmM Unit := do bytes [rex true r 0 0, 0x8D, modrm 0 r 5]; rel32To l

-- intrinsics
def syscall : AsmM Unit := bytes [0x0F, 0x05]
def mfence : AsmM Unit := bytes [0x0F, 0xAE, 0xF0]
def lfence : AsmM Unit := bytes [0x0F, 0xAE, 0xE8]
def pause : AsmM Unit := bytes [0xF3, 0x90]
def rdtsc : AsmM Unit := bytes [0x0F, 0x31]
def ud2 : AsmM Unit := bytes [0x0F, 0x0B]
/-- lock xadd [base], src -/
def lockXadd (base src : Reg) : AsmM Unit := do bytes [0xF0, rex true src 0 base, 0x0F, 0xC1]; memOp src base 0
/-- lock cmpxchg [base], src  (rax = expected) -/
def lockCmpxchg (base src : Reg) : AsmM Unit := do bytes [0xF0, rex true src 0 base, 0x0F, 0xB1]; memOp src base 0
/-- xchg [base], src (implicitly locked) -/
def xchgM (base src : Reg) : AsmM Unit := do bytes [rex true src 0 base, 0x87]; memOp src base 0

/-- cpuid (clobbers rax/rbx/rcx/rdx; the codegen wrapper saves what it must) -/
def cpuid : AsmM Unit := bytes [0x0F, 0xA2]
/-- xgetbv (ecx = xcr index; result edx:eax) -/
def xgetbv : AsmM Unit := bytes [0x0F, 0x01, 0xD0]

/-- EVEX prefix for 512-bit forms. `r` = ModRM.reg, `b` = ModRM.rm / base, `v` = EVEX.vvvv
    source, `mm` 1=0F 2=0F38 3=0F3A, `pp` 0=none 1=66 2=F3 3=F2, `w` = operand width bit.
    Vector length is fixed at 512 (P2 L=1; V' accounts for rm ≥ 16). Verified byte-for-byte
    against GNU as encodings of the same instructions. -/
def evexOp (r b v mm pp : Nat) (w : Bool) (opc : Nat) : AsmM Unit :=
  bytes [0x62,
    (if (r >>> 3) % 2 == 1 then 0 else 0x80) ||| 0x40 |||
      (if (b >>> 3) % 2 == 1 then 0 else 0x20) ||| (if r ≥ 16 then 0 else 0x10) ||| mm,
    (if w then 0x80 else 0) ||| ((15 - v % 16) <<< 3) ||| 0x04 ||| pp,
    (if b ≥ 16 then 0x40 else 0x48),
    opc]
/-- EVEX reg,reg,reg form: dst := op(src1 = vvvv, src2 = rm), 512-bit -/
def eRRR (mm pp : Nat) (w : Bool) (opc dst s1 s2 : Nat) : AsmM Unit := do
  evexOp dst s2 s1 mm pp w opc; byte (modrm 3 dst s2)
/-- EVEX reg, [base+disp] form (vvvv = s1), 512-bit -/
def eRM (mm pp : Nat) (w : Bool) (opc dst s1 base : Nat) (d : Int) : AsmM Unit := do
  evexOp dst base s1 mm pp w opc; memOp32 dst base d
/-- EVEX shift by immediate: vvvv = dst (ignored), rm = src, reg = opcode extension, 512-bit -/
def eShiftI (pp : Nat) (w : Bool) (opc ext dst src n : Nat) : AsmM Unit := do
  evexOp ext src dst 1 pp w opc; byte (modrm 3 ext src); byte n

/-- REX prefix for the legacy-encoded SHA-NI forms when an xmm register is 8..15
    (REX.R extends the modrm reg field = dst, REX.B extends the rm field = src/base). -/
def shaRex (dst src : Nat) : AsmM Unit :=
  let r := (if dst ≥ 8 then 4 else 0) + (if src ≥ 8 then 1 else 0)
  if r == 0 then pure () else byte (0x40 + r)
/-- SHA-NI: sha256rnds2 dst, src (xmm0 = message dwords, implicit) -/
def sha256rnds2 (dst src : Nat) : AsmM Unit := do shaRex dst src; bytes [0x0F, 0x38, 0xCB, modrm 3 dst src]
/-- SHA-NI: sha256rnds2 dst, [base+disp] -/
def sha256rnds2m (dst base : Nat) (d : Int) : AsmM Unit := do shaRex dst base; bytes [0x0F, 0x38, 0xCB]; memOp dst base d
/-- SHA-NI: sha256msg1 dst, src -/
def sha256msg1 (dst src : Nat) : AsmM Unit := do shaRex dst src; bytes [0x0F, 0x38, 0xCC, modrm 3 dst src]
/-- SHA-NI: sha256msg2 dst, src -/
def sha256msg2 (dst src : Nat) : AsmM Unit := do shaRex dst src; bytes [0x0F, 0x38, 0xCD, modrm 3 dst src]
/-- SHA-NI: sha256msg2 dst, [base+disp] -/
def sha256msg2m (dst base : Nat) (d : Int) : AsmM Unit := do shaRex dst base; bytes [0x0F, 0x38, 0xCD]; memOp dst base d

/-- Patch all rel32 fixups. -/
def resolve (s : AsmState) : Except String ByteArray := do
  let mut c := s.code
  for (p, l) in s.fixups do
    let some t := s.labels.get? l | throw s!"unbound label {l}"
    let rel : Int := (t : Int) - ((p + 4 : Nat) : Int)
    let u : Nat := (if rel < 0 then rel + 4294967296 else rel).toNat
    for i in [0:4] do
      c := c.set! (p+i) ((u >>> (8*i)) % 256).toUInt8
  return c

end Lsc.X64
