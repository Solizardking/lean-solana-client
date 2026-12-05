import Kit.Step

/-!
# Program derived addresses: who may sign a call

A program signs a call to another program for an account in one of two ways: the account signed the
transaction (the caller holds its signature), or the account's address is a program derived address of the
caller, `createProgramAddress seeds programId` for seeds the caller passes with the call. Agave's runtime
refuses any other call that asks for a signature (`PrivilegeEscalation`).

lean-svm's `sysInvokeSignedC` hands a call to `SvmState.cpiHandler` without that check, so a proof about a
program can say nothing about signatures unless the handler is assumed to make it. `AgaveSigners` is that
assumption, stated over what the call's memory says: its account metas and its seed groups, decoded here as
the runtime reads them. It is a hypothesis modelling Agave, not a theorem about Agave; lean-amm's
`RefineRuntime.handler` implements the same rule executably (with the same `createProgramAddress` and the same
off-curve test) and agreed with Agave's runtime on all 6,218 cases of the refinement check.

`createProgramAddress` is concrete: lean-svm's SHA-256 of the seeds, the program id and
"ProgramDerivedAddress", refused when the hash is a point of ed25519 (`onCurve`: y below 2^255, reduced mod p,
is a point when (y² − 1)(d·y² + 1) is zero or a square mod p, by Euler's criterion; this is what
curve25519-dalek's decompression accepts). Nothing is proven about SHA-256 or the curve: the theorems hold for
whatever the function computes.

`sysInvokeSignedC_signer_derived`: under `AgaveSigners`, when a call succeeds, every account it marks signer
that the caller does not hold as signer has an address derived from one of the seed groups passed.
`authority_signed_by_seeds` is the form a program uses: an authority that did not sign the transaction can
only have authorized a successful call through seeds that derive it.
-/

namespace Kit

open LeanSVM

abbrev Mem := UInt64 → UInt8

/-- The `n` bytes at `a`. -/
def bytesAt (mem : Mem) (a : UInt64) (n : Nat) : ByteArray :=
  ⟨((List.range n).map fun i => mem (a + i.toUInt64)).toArray⟩

/-- ed25519: is this 32-byte string the encoding of a point? (as lean-amm's `RefineRuntime.onCurve`) -/
def onCurve (h : ByteArray) : Bool := Id.run do
  let p : Nat := 2 ^ 255 - 19
  let d : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555
  let powMod (b e : Nat) : Nat := Id.run do
    let mut r := 1
    let mut x := b % p
    let mut k := e
    for _ in [0:256] do
      if k % 2 == 1 then r := r * x % p
      x := x * x % p
      k := k / 2
    return r
  let mut y := 0
  for i in [0:32] do
    y := y + (h.get! i).toNat * 256 ^ i
  y := y % 2 ^ 255 % p
  let yy := y * y % p
  let w := (yy + p - 1) % p * ((d * yy + 1) % p) % p
  return w == 0 || powMod w ((p - 1) / 2) == 1

/-- Solana's `create_program_address`: at most 16 seeds of at most 32 bytes each; the SHA-256 of the seeds,
the program id and "ProgramDerivedAddress", unless that is a point of the curve. -/
def createProgramAddress (seeds : List ByteArray) (programId : ByteArray) : Option ByteArray :=
  if seeds.length > 16 || seeds.any (·.size > 32) then none
  else
    let h : ByteArray :=
      ⟨(Sha256.hash ((seeds.foldl (· ++ ·) ByteArray.empty ++ programId ++ "ProgramDerivedAddress".toUTF8).toList)).toArray⟩
    if onCurve h then none else some h

/-- One seed group (`SolSignerSeedC { addr, len }` slices at `arr`, `n` of them). A seed is read up to 33
bytes, enough to see one longer than 32 (which no address derives from). -/
def decodeSeedGroup (mem : Mem) (arr : UInt64) : Nat → List ByteArray
  | 0 => []
  | k + 1 => bytesAt mem (readU64m mem arr) (min (readU64m mem (arr + 8)).toNat 33) ::
      decodeSeedGroup mem (arr + 16) k
where readU64m (mem : Mem) (a : UInt64) : UInt64 := ({ mem := mem } : SvmState).readU64 a

/-- The seed groups passed with a call (`SolSignerSeedsC { addr, len }` at `seedsPtr`, `n` of them). -/
def decodeSeeds (mem : Mem) (seedsPtr : UInt64) : Nat → List (List ByteArray)
  | 0 => []
  | k + 1 =>
    decodeSeedGroup mem (decodeSeedGroup.readU64m mem seedsPtr)
        (decodeSeedGroup.readU64m mem (seedsPtr + 8)).toNat ::
      decodeSeeds mem (seedsPtr + 16) k

/-- One `SolAccountMeta { pubkey : *const Pubkey, is_writable : u8, is_signer : u8 }` of a call. -/
structure Meta where
  keyPtr : UInt64
  isWritable : Bool
  isSigner : Bool

/-- The `n` account metas at `metasPtr` (16 bytes each). -/
def decodeMetas (mem : Mem) (metasPtr : UInt64) : Nat → List Meta
  | 0 => []
  | k + 1 => { keyPtr := decodeSeedGroup.readU64m mem metasPtr, isWritable := mem (metasPtr + 8) != 0,
               isSigner := mem (metasPtr + 9) != 0 } :: decodeMetas mem (metasPtr + 16) k

/-- The addresses a call asks signatures for. -/
def signerKeys (mem : Mem) (inv : CpiInvocation) : List ByteArray :=
  ((decodeMetas mem inv.metasPtr inv.metasLen.toNat).filter (·.isSigner)).map fun m => bytesAt mem m.keyPtr 32

/-- The addresses a call's seed groups derive with the caller's program id. -/
def Derived (mem : Mem) (inv : CpiInvocation) (programId : ByteArray) (k : ByteArray) : Prop :=
  ∃ g ∈ decodeSeeds mem inv.seedsPtr inv.seedsLen.toNat, createProgramAddress g programId = some k

/-- Agave's signer rule, as a property of a call handler: whenever it lets a call succeed, every address the
call asks a signature for is one the caller holds as signer, or one derived from the seeds passed with the
call and the caller's program id. -/
def AgaveSigners (h : Mem → CpiInvocation → UInt64 × Mem) (callerSigned : ByteArray → Prop)
    (programId : ByteArray) : Prop :=
  ∀ mem inv, (h mem inv).1 = 0 → ∀ k ∈ signerKeys mem inv, callerSigned k ∨ Derived mem inv programId k

/-- A call that succeeds, under Agave's rule: every address it asked a signature for that the caller does not
hold as signer was derived from one of the seed groups passed with it. -/
theorem sysInvokeSignedC_signer_derived {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    {callerSigned : ByteArray → Prop} {programId k : ByteArray}
    (hA : AgaveSigners s.cpiHandler callerSigned programId)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hk : k ∈ signerKeys s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen))
    (hns : ¬ callerSigned k) :
    ∃ g ∈ decodeSeeds s.mem seedsPtr seedsLen.toNat, createProgramAddress g programId = some k := by
  unfold sysInvokeSignedC at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hrc; simp only [SvmStep.ok.injEq] at h; rw [h.1] at hrc; simp at hrc
    · rename_i hrc
      have h0 : (s.cpiHandler s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)).1 = 0 := by
        simpa using hrc
      exact (hA _ _ h0 k hk).resolve_left hns

/-- The caller's signers: the keys of its input accounts whose signer flag is set, in the state the
instruction began in (the runtime's record, which the program cannot change). -/
def InputSigners (s0 : SvmState) (accs : List AccountView) (k : ByteArray) : Prop :=
  ∃ a ∈ accs, s0.readU8 (a + 1) ≠ 0 ∧ bytesAt s0.mem (a + 8) 32 = k

/-- The form a program uses: if `authority` (its key, as the instruction began) signed none of the
caller's input accounts, any successful call that asked for the authority's signature was made with seeds
deriving it from the program's id. -/
theorem authority_signed_by_seeds {s0 s s' : SvmState} {accs : List AccountView} {programId auth : ByteArray}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (hA : AgaveSigners s.cpiHandler (InputSigners s0 accs) programId)
    (hnot : ∀ a ∈ accs, bytesAt s0.mem (a + 8) 32 = auth → s0.readU8 (a + 1) = 0)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hk : auth ∈ signerKeys s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)) :
    ∃ g ∈ decodeSeeds s.mem seedsPtr seedsLen.toNat, createProgramAddress g programId = some auth :=
  sysInvokeSignedC_signer_derived hA h hk fun ⟨a, ha, hs, hkey⟩ => hs (hnot a ha hkey)

/-! Checked against Solana's CLI (`solana find-program-derived-address <token program> string:vault`, which
gives bump 254): with bump 255 the hash is on the curve, with 254 it is the address the CLI prints. -/
private def tokenProgramId : ByteArray := ⟨#[6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235,
  121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169]⟩
#guard (createProgramAddress ["vault".toUTF8, ⟨#[255]⟩] tokenProgramId).isNone
#guard createProgramAddress ["vault".toUTF8, ⟨#[254]⟩] tokenProgramId == some ⟨#[144, 115, 116, 0, 36, 97, 33,
  166, 56, 200, 222, 169, 250, 81, 111, 4, 45, 52, 211, 8, 77, 190, 60, 145, 97, 178, 37, 128, 245, 248, 218, 229]⟩

end Kit
