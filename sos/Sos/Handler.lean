import Kit
import Sos.MemLemmas

/-!
# `sosHandler`: the System program, SPL Token, Token-2022 and SPL Memo under Agave's signer rule, as a Lean function

lean-svm hands every call to another program to `SvmState.cpiHandler`, a function about which nothing is known,
so lean-solana-kit (and lean-amm) state what token and system calls do as *hypotheses* about that function
(`Kit.TransferCheckedSpec`, `Kit.MintToSpec`, `Kit.BurnSpec`, `Kit.AllocateZeroSpec`, `Kit.AgaveSigners`).

Here the handler is written down: `sosHandler programId callerSigners` checks Agave's signer rule (every account a
call asks a signature for is one the caller holds as signer, or the address of one of the seed groups passed with
the call under the caller's program id: `invoke_signed` with PDA seeds) and then runs

* System program: `Transfer` (2), `CreateAccount` (0), `Allocate` (8);
* SPL Token and Token-2022 (both program ids): `Transfer` (3), `TransferChecked` (12), `MintTo` (7), `Burn` (8);
* SPL Memo v2 (UTF-8 data, every named account a signer) and legacy v1 (UTF-8 data): no write at all,

each with the checks the real program makes on the fields modelled (mints, owners, authority signatures, decimals,
balances, overflow, writability, account sizes), refusing everything else. `Sos.Specs` proves it satisfies every one
of the kit's hypotheses, so a theorem stated under them holds outright for `sosHandler`.

What it does not model (refused or ignored, listed in ASSUMPTIONS.md): delegates, frozen accounts, close
authorities, Token-2022 extensions (fees, hooks), rent exemption, the System program's owner check on the funder,
self-transfers (refused here; a no-op on chain), and compute-unit limits (theorems are about runs that finish).
-/

namespace Sos.Cpi
open LeanSVM

abbrev Key4 := UInt64 × UInt64 × UInt64 × UInt64

/-- The System program's id (32 zero bytes), and SPL Token's and Token-2022's, as four little-endian words. -/
def SYSTEM : Key4 := (0, 0, 0, 0)
def TOKEN : Key4 := (0x93a165d7e1f6dd06, 0xac79ebce46e1cbd9, 0x91375b5fed85b41c, 0xa900ff7e85f58c3a)
def TOKEN22 : Key4 := (0xde8f75eee1f6dd06, 0xdacd6ce4bc5d4218, 0x270db9834dfc1ab6, 0xfc8ba1d828f9bdfe)
/-- SPL Memo v2 (`MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr`) and the legacy v1
(`Memo1UhkJRfHyvLMcVucJwxXeuD728EqVDDwQDxFMNo`), as four little-endian words. -/
def MEMO : Key4 := (0x062129995a534a05, 0x7c38da6071e8244d, 0x81bb92bcddb5357c, 0x8d44054140a81fe4)
def MEMO1 : Key4 := (0x82c85df850534a05, 0x298a787256a514d6, 0x06a6d0abab1edf6d, 0xa0f6eef432498878)

/-! ## Instruction data, read from the bytes the call carries (not from where they lie) -/

def lb (l : List UInt8) (o : Nat) : UInt8 := l.getD o 0
def le32 (l : List UInt8) (o : Nat) : UInt32 :=
  (lb l o).toUInt32 ||| ((lb l (o + 1)).toUInt32 <<< 8) ||| ((lb l (o + 2)).toUInt32 <<< 16) |||
    ((lb l (o + 3)).toUInt32 <<< 24)
def le64 (l : List UInt8) (o : Nat) : UInt64 := (le32 l o).toUInt64 ||| ((le32 l (o + 4)).toUInt64 <<< 32)
def keyOf (l : List UInt8) : Key4 := (le64 l 0, le64 l 8, le64 l 16, le64 l 24)

/-- An account info's key. -/
def keyB (mem : Mem) (i : CpiAccountInfo) : ByteArray := Kit.bytesAt mem i.keyPtr 32

/-- Two 8-byte words that do not overlap (no wrap). -/
def Apart (a b : UInt64) : Prop := a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat

instance (a b : UInt64) : Decidable (Apart a b) := by unfold Apart; infer_instance

/-! ## SPL Token / Token-2022 -/

/-- `TransferChecked` (12): `[source W, mint, destination W, authority S]`. -/
def tcCond (sk : List ByteArray) (mem : Mem) (amt : UInt64) (dec : UInt8) (src mint dst auth : CpiAccountInfo) : Prop :=
  Kit.bytesAt mem src.dataPtr 32 = Kit.bytesAt mem mint.keyPtr 32 ∧
  Kit.bytesAt mem dst.dataPtr 32 = Kit.bytesAt mem mint.keyPtr 32 ∧
  Kit.bytesAt mem (src.dataPtr + 32) 32 = Kit.bytesAt mem auth.keyPtr 32 ∧ mem (mint.dataPtr + 44) = dec ∧
  src.isWritable = true ∧ dst.isWritable = true ∧ 165 ≤ src.dataLen ∧ 165 ≤ dst.dataLen ∧
  amt.toNat ≤ (Kit.rd mem (src.dataPtr + 64)).toNat ∧ (Kit.rd mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
  Apart (src.dataPtr + 64) (dst.dataPtr + 64) ∧ keyB mem auth ∈ sk

/-- `Transfer` (3): `[source W, destination W, authority S]`. -/
def ttCond (sk : List ByteArray) (mem : Mem) (amt : UInt64) (src dst auth : CpiAccountInfo) : Prop :=
  Kit.bytesAt mem src.dataPtr 32 = Kit.bytesAt mem dst.dataPtr 32 ∧
  Kit.bytesAt mem (src.dataPtr + 32) 32 = Kit.bytesAt mem auth.keyPtr 32 ∧
  src.isWritable = true ∧ dst.isWritable = true ∧ 165 ≤ src.dataLen ∧ 165 ≤ dst.dataLen ∧
  amt.toNat ≤ (Kit.rd mem (src.dataPtr + 64)).toNat ∧ (Kit.rd mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
  Apart (src.dataPtr + 64) (dst.dataPtr + 64) ∧ keyB mem auth ∈ sk

/-- A token move: `amt` from the word at `a` to the word at `b` (both read before either is written). -/
def moveOut (mem : Mem) (amt a b : UInt64) : Mem :=
  ((({ mem := mem } : SvmState).writeU64 a (Kit.rd mem a - amt)).writeU64 b (Kit.rd mem b + amt)).mem

/-- `MintTo` (7): `[mint W, destination W, mint authority S]`. -/
def mtCond (sk : List ByteArray) (mem : Mem) (amt : UInt64) (mint dst auth : CpiAccountInfo) : Prop :=
  Kit.bytesAt mem dst.dataPtr 32 = Kit.bytesAt mem mint.keyPtr 32 ∧
  Kit.bytesAt mem mint.dataPtr 4 = ⟨#[1, 0, 0, 0]⟩ ∧ Kit.bytesAt mem (mint.dataPtr + 4) 32 = Kit.bytesAt mem auth.keyPtr 32 ∧
  mint.isWritable = true ∧ dst.isWritable = true ∧ 82 ≤ mint.dataLen ∧ 165 ≤ dst.dataLen ∧
  (Kit.rd mem (mint.dataPtr + 36)).toNat + amt.toNat < 2 ^ 64 ∧
  (Kit.rd mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
  Apart (mint.dataPtr + 36) (dst.dataPtr + 64) ∧ keyB mem auth ∈ sk

def addOut (mem : Mem) (amt a b : UInt64) : Mem :=
  ((({ mem := mem } : SvmState).writeU64 a (Kit.rd mem a + amt)).writeU64 b (Kit.rd mem b + amt)).mem

/-- `Burn` (8): `[account W, mint W, owner S]`. -/
def bnCond (sk : List ByteArray) (mem : Mem) (amt : UInt64) (acct mint auth : CpiAccountInfo) : Prop :=
  Kit.bytesAt mem acct.dataPtr 32 = Kit.bytesAt mem mint.keyPtr 32 ∧
  Kit.bytesAt mem (acct.dataPtr + 32) 32 = Kit.bytesAt mem auth.keyPtr 32 ∧
  acct.isWritable = true ∧ mint.isWritable = true ∧ 165 ≤ acct.dataLen ∧ 82 ≤ mint.dataLen ∧
  amt.toNat ≤ (Kit.rd mem (acct.dataPtr + 64)).toNat ∧ amt.toNat ≤ (Kit.rd mem (mint.dataPtr + 36)).toNat ∧
  Apart (acct.dataPtr + 64) (mint.dataPtr + 36) ∧ keyB mem auth ∈ sk

def subOut (mem : Mem) (amt a b : UInt64) : Mem :=
  ((({ mem := mem } : SvmState).writeU64 a (Kit.rd mem a - amt)).writeU64 b (Kit.rd mem b - amt)).mem

instance (sk mem amt dec src mint dst auth) : Decidable (tcCond sk mem amt dec src mint dst auth) := by
  unfold tcCond; infer_instance
instance (sk mem amt src dst auth) : Decidable (ttCond sk mem amt src dst auth) := by unfold ttCond; infer_instance
instance (sk mem amt mint dst auth) : Decidable (mtCond sk mem amt mint dst auth) := by unfold mtCond; infer_instance
instance (sk mem amt acct mint auth) : Decidable (bnCond sk mem amt acct mint auth) := by unfold bnCond; infer_instance

def tcBr (sk : List ByteArray) (d : List UInt8) (mem : Mem) : List CpiAccountInfo → UInt64 × Mem
  | src :: mint :: dst :: auth :: _ =>
    if tcCond sk mem (le64 d 1) (lb d 9) src mint dst auth then
      (0, moveOut mem (le64 d 1) (src.dataPtr + 64) (dst.dataPtr + 64)) else (1, mem)
  | _ => (1, mem)

def ttBr (sk : List ByteArray) (d : List UInt8) (mem : Mem) : List CpiAccountInfo → UInt64 × Mem
  | src :: dst :: auth :: _ =>
    if ttCond sk mem (le64 d 1) src dst auth then
      (0, moveOut mem (le64 d 1) (src.dataPtr + 64) (dst.dataPtr + 64)) else (1, mem)
  | _ => (1, mem)

def mtBr (sk : List ByteArray) (d : List UInt8) (mem : Mem) : List CpiAccountInfo → UInt64 × Mem
  | mint :: dst :: auth :: _ =>
    if mtCond sk mem (le64 d 1) mint dst auth then
      (0, addOut mem (le64 d 1) (mint.dataPtr + 36) (dst.dataPtr + 64)) else (1, mem)
  | _ => (1, mem)

def bnBr (sk : List ByteArray) (d : List UInt8) (mem : Mem) : List CpiAccountInfo → UInt64 × Mem
  | acct :: mint :: auth :: _ =>
    if bnCond sk mem (le64 d 1) acct mint auth then
      (0, subOut mem (le64 d 1) (acct.dataPtr + 64) (mint.dataPtr + 36)) else (1, mem)
  | _ => (1, mem)

def tokenCore (sk : List ByteArray) (d : List UInt8) (mem : Mem) (infos : List CpiAccountInfo) : UInt64 × Mem :=
  if d.length < 1 then (1, mem)
  else if lb d 0 = 12 then (if d.length < 10 then (1, mem) else tcBr sk d mem infos)
  else if lb d 0 = 3 then (if d.length < 9 then (1, mem) else ttBr sk d mem infos)
  else if lb d 0 = 7 then (if d.length < 9 then (1, mem) else mtBr sk d mem infos)
  else if lb d 0 = 8 then (if d.length < 9 then (1, mem) else bnBr sk d mem infos)
  else (1, mem)

/-! ## System program -/

/-- `Transfer` (2): `[from W S, to W]`. -/
def stCond (sk : List ByteArray) (mem : Mem) (amt : UInt64) (src dst : CpiAccountInfo) : Prop :=
  src.isWritable = true ∧ dst.isWritable = true ∧ keyB mem src ∈ sk ∧
  amt.toNat ≤ (Kit.rd mem src.lamportsPtr).toNat ∧ (Kit.rd mem dst.lamportsPtr).toNat + amt.toNat < 2 ^ 64 ∧
  Apart src.lamportsPtr dst.lamportsPtr

/-- `CreateAccount` (0): `[funder W S, new W S]`, data: lamports, space, owner. The new account must hold no
lamports and no data. -/
def caCond (sk : List ByteArray) (mem : Mem) (lam space : UInt64) (fund new : CpiAccountInfo) : Prop :=
  fund.isWritable = true ∧ new.isWritable = true ∧ keyB mem fund ∈ sk ∧ keyB mem new ∈ sk ∧
  Kit.rd mem new.lamportsPtr = 0 ∧ new.dataLen = 0 ∧ Kit.rd mem (new.lamportsPtr + 8) = 0 ∧ space ≤ 10240 ∧
  lam.toNat ≤ (Kit.rd mem fund.lamportsPtr).toNat ∧ Apart fund.lamportsPtr new.lamportsPtr

/-- `Allocate` (8): `[account W S]`; the account must have no data. -/
def alCond (sk : List ByteArray) (mem : Mem) (space : UInt64) (acc : CpiAccountInfo) : Prop :=
  acc.isWritable = true ∧ keyB mem acc ∈ sk ∧ acc.dataLen = 0 ∧ space ≤ 10240

instance (sk mem amt src dst) : Decidable (stCond sk mem amt src dst) := by unfold stCond; infer_instance
instance (sk mem lam space fund new) : Decidable (caCond sk mem lam space fund new) := by unfold caCond; infer_instance
instance (sk mem space acc) : Decidable (alCond sk mem space acc) := by unfold alCond; infer_instance

/-- An account given `space` zero bytes of data: its info's length word, its own length word, its data. -/
def allocOut (mem : Mem) (space : UInt64) (acc : CpiAccountInfo) : Mem :=
  memZeroBytes (((({ mem := mem } : SvmState).writeU64 (acc.infoPtr + 16) space).writeU64 (acc.lamportsPtr + 8)
    space).mem) acc.dataPtr space.toNat

def stBr (sk : List ByteArray) (d : List UInt8) (mem : Mem) : List CpiAccountInfo → UInt64 × Mem
  | src :: dst :: _ =>
    if stCond sk mem (le64 d 4) src dst then
      (0, moveOut mem (le64 d 4) src.lamportsPtr dst.lamportsPtr) else (1, mem)
  | _ => (1, mem)

def caBr (sk : List ByteArray) (d : List UInt8) (mem : Mem) : List CpiAccountInfo → UInt64 × Mem
  | fund :: new :: _ =>
    if caCond sk mem (le64 d 4) (le64 d 12) fund new then
      (0, Spec.M.wbytes (allocOut (moveOut mem (le64 d 4) fund.lamportsPtr new.lamportsPtr) (le64 d 12) new)
        new.ownerPtr ((d.drop 20).take 32))
    else (1, mem)
  | _ => (1, mem)

def alBr (sk : List ByteArray) (d : List UInt8) (mem : Mem) : List CpiAccountInfo → UInt64 × Mem
  | acc :: _ =>
    if alCond sk mem (le64 d 4) acc then
      (0, if le64 d 4 = 0 then mem else allocOut mem (le64 d 4) acc) else (1, mem)
  | _ => (1, mem)

def systemCore (sk : List ByteArray) (d : List UInt8) (mem : Mem) (infos : List CpiAccountInfo) : UInt64 × Mem :=
  if d.length < 4 then (1, mem)
  else if le32 d 0 = 2 then (if d.length < 12 then (1, mem) else stBr sk d mem infos)
  else if le32 d 0 = 0 then (if d.length < 52 then (1, mem) else caBr sk d mem infos)
  else if le32 d 0 = 8 then (if d.length < 12 then (1, mem) else alBr sk d mem infos)
  else (1, mem)

/-! ## SPL Memo -/

/-- The memo's bytes are UTF-8 (both versions: `core::str::from_utf8`). -/
def utf8 (d : List UInt8) : Prop := ByteArray.validateUTF8 ⟨d.toArray⟩ = true

/-- Memo v2 asks every account the instruction names to have signed: with `nm` metas, the signer keys
(the metas flagged signer) are all `nm` of them. v1 asks nothing of the accounts. -/
def memoCond (v2 : Bool) (sk : List ByteArray) (nm : Nat) (d : List UInt8) : Prop :=
  utf8 d ∧ (v2 = true → sk.length = nm)

instance (v2 : Bool) (sk : List ByteArray) (nm : Nat) (d : List UInt8) : Decidable (memoCond v2 sk nm d) := by
  unfold memoCond utf8; infer_instance

/-- A memo writes nothing: on success the proposal is the memory as it was. -/
def memoCore (v2 : Bool) (sk : List ByteArray) (nm : Nat) (d : List UInt8) (mem : Mem) : UInt64 × Mem :=
  if memoCond v2 sk nm d then (0, mem) else (1, mem)

/-! ## The handler -/

def core (pk : Key4) (sk : List ByteArray) (nm : Nat) (d : List UInt8) (mem : Mem) (infos : List CpiAccountInfo) :
    UInt64 × Mem :=
  if pk = SYSTEM then systemCore sk d mem infos
  else if pk = TOKEN ∨ pk = TOKEN22 then tokenCore sk d mem infos
  else if pk = MEMO then memoCore true sk nm d mem
  else if pk = MEMO1 then memoCore false sk nm d mem
  else (1, mem)

/-- Agave's signer rule: every key the call asks a signature for is held by the caller as signer (`cs`), or is
`create_program_address` of one of the seed groups passed with the call under the caller's program id `pid`. -/
def signersOk (pid : ByteArray) (cs : List ByteArray) (mem : Mem) (inv : CpiInvocation) : Bool :=
  (Kit.signerKeys mem inv).all fun k =>
    decide (k ∈ cs) || (Kit.decodeSeeds mem inv.seedsPtr inv.seedsLen.toNat).any fun g =>
      Kit.createProgramAddress g pid == some k

def sosHandler (pid : ByteArray) (cs : List ByteArray) (mem : Mem) (inv : CpiInvocation) : UInt64 × Mem :=
  if signersOk pid cs mem inv then
    core (keyOf (Spec.bytesAt mem inv.progKeyPtr 32)) (Kit.signerKeys mem inv) inv.metasLen.toNat
      (Spec.bytesAt mem inv.dataPtr inv.dataLen.toNat) mem inv.infos
  else (1, mem)

end Sos.Cpi
