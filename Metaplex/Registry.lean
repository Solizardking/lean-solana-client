/-
# Metaplex Agent Registry slice

Identity registration, one executive profile per authority, delegate and
revoke of execution, and a token slot that stays empty until set. Once set,
the mint cannot be changed, replaced, or unset.

PDA seeds match the registry:
* identity: `agent_identity` and the asset
* executive profile: `executive_profile` and the authority

Linking a token is permanent. `registerPTokenAgent` only registers; it does
not call `setToken`.
-/

namespace Metaplex.Registry

abbrev Addr := List Nat

/-- Lean 4.36's `Except` has no `DecidableEq`. The registry proofs compare
    concrete `Except` results with `decide`. -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y =>
    if h : x = y then isTrue (h ▸ rfl)
    else isFalse (fun h' => by cases h'; exact h rfl)
  | .ok x, .ok y =>
    if h : x = y then isTrue (h ▸ rfl)
    else isFalse (fun h' => by cases h'; exact h rfl)
  | .error _, .ok _ => isFalse (fun h => by cases h)
  | .ok _, .error _ => isFalse (fun h => by cases h)

inductive RErr where
  | duplicateIdentity
  | duplicateExecutive
  | missingIdentity
  | missingExecutive
  | notOwner
  | tokenAlreadySet
  | tokenUnset
  | notDelegated
  deriving DecidableEq, Repr

structure Identity where
  asset : Addr
  owner : Addr
  token : Option Addr
  deriving DecidableEq, Repr

structure Executive where
  authority : Addr
  deriving DecidableEq, Repr

structure Delegation where
  asset : Addr
  authority : Addr
  deriving DecidableEq, Repr

structure RegState where
  identities : List Identity
  executives : List Executive
  delegations : List Delegation
  deriving DecidableEq, Repr

def RegState.empty : RegState :=
  { identities := [], executives := [], delegations := [] }

/-- ASCII of `agent_identity`. -/
def seedAgentIdentity : Addr :=
  [0x61, 0x67, 0x65, 0x6e, 0x74, 0x5f, 0x69, 0x64, 0x65, 0x6e, 0x74, 0x69, 0x74, 0x79]

/-- ASCII of `executive_profile`. -/
def seedExecutiveProfile : Addr :=
  [0x65, 0x78, 0x65, 0x63, 0x75, 0x74, 0x69, 0x76, 0x65, 0x5f,
   0x70, 0x72, 0x6f, 0x66, 0x69, 0x6c, 0x65]

def identityPda (asset : Addr) : Addr :=
  seedAgentIdentity ++ asset

def executiveProfilePda (authority : Addr) : Addr :=
  seedExecutiveProfile ++ authority

def findIdentity (s : RegState) (asset : Addr) : Option Identity :=
  s.identities.find? fun i => i.asset == asset

def registerAgent (s : RegState) (asset owner : Addr) : Except RErr RegState :=
  if s.identities.any fun i => i.asset == asset then .error .duplicateIdentity
  else .ok { s with identities := s.identities ++ [{ asset, owner, token := none }] }

def registerExecutive (s : RegState) (authority : Addr) : Except RErr RegState :=
  if s.executives.any fun e => e.authority == authority then .error .duplicateExecutive
  else .ok { s with executives := s.executives ++ [{ authority }] }

/-- Only the asset owner can delegate, and only to an existing executive profile. -/
def delegateExec (s : RegState) (asset authority signer : Addr) : Except RErr RegState :=
  match findIdentity s asset with
  | none => .error .missingIdentity
  | some id =>
    if id.owner != signer then .error .notOwner
    else if !s.executives.any fun e => e.authority == authority then .error .missingExecutive
    else if s.delegations.any fun d => d.asset == asset && d.authority == authority then
      .ok s
    else .ok { s with delegations := s.delegations ++ [{ asset, authority }] }

/-- Owner or the executive authority may revoke. Future executes fail. -/
def revokeExec (s : RegState) (asset authority signer : Addr) : Except RErr RegState :=
  if !s.delegations.any fun d => d.asset == asset && d.authority == authority then
    .error .notDelegated
  else
    match findIdentity s asset with
    | none => .error .missingIdentity
    | some id =>
      if signer != id.owner && signer != authority then .error .notOwner
      else .ok { s with
        delegations := s.delegations.filter fun d =>
          !(d.asset == asset && d.authority == authority) }

def executeAs (s : RegState) (asset authority : Addr) : Except RErr Unit :=
  if s.delegations.any fun d => d.asset == asset && d.authority == authority then .ok ()
  else .error .notDelegated

/-- Set the token once. A second set, including a different mint, is rejected. -/
def setToken (s : RegState) (asset mint : Addr) : Except RErr RegState :=
  match findIdentity s asset with
  | none => .error .missingIdentity
  | some id =>
    match id.token with
    | some _ => .error .tokenAlreadySet
    | none => .ok { s with
        identities := s.identities.map fun i =>
          if i.asset == asset then { i with token := some mint } else i }

/-- There is no successful unset. Empty stays empty; a set mint stays set. -/
def unsetToken (s : RegState) (asset : Addr) : Except RErr RegState :=
  match findIdentity s asset with
  | none => .error .missingIdentity
  | some id =>
    match id.token with
    | none => .error .tokenUnset
    | some _ => .error .tokenAlreadySet

def tokenOf (s : RegState) (asset : Addr) : Option (Option Addr) :=
  (findIdentity s asset).map fun i => i.token

/-! The p-token agent. Registration does not bind a token. -/

def pTokenAsset : Addr :=
  [0x70, 0x2d, 0x74, 0x6f, 0x6b, 0x65, 0x6e, 0x2d, 0x61, 0x67, 0x65, 0x6e, 0x74,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def pTokenOwner : Addr := List.replicate 32 0x11

def registerPTokenAgent (s : RegState) : Except RErr RegState :=
  registerAgent s pTokenAsset pTokenOwner

/-! A different agent used only to show that a second bind is rejected. -/

def bindDemoAsset : Addr := List.replicate 32 0xB1
def bindDemoMint : Addr := List.replicate 32 0xB2
def bindDemoOwner : Addr := List.replicate 32 0x11

def demoExec : Addr := List.replicate 32 0xE1

def demoAsset : Addr := List.replicate 32 0xD1
def demoOwner : Addr := List.replicate 32 0x11
def demoMint : Addr := List.replicate 32 0xD2
def demoMintOther : Addr := List.replicate 32 0xD3

def pTokenRegistered : Except RErr RegState :=
  registerPTokenAgent RegState.empty

def secondSetOnDemo : Except RErr RegState :=
  match registerAgent RegState.empty demoAsset demoOwner with
  | .error e => .error e
  | .ok s =>
    match setToken s demoAsset demoMint with
    | .error e => .error e
    | .ok s => setToken s demoAsset demoMintOther

def unsetOnEmptyToken : Except RErr RegState :=
  match registerPTokenAgent RegState.empty with
  | .error e => .error e
  | .ok s => unsetToken s pTokenAsset

def unsetAfterSet : Except RErr RegState :=
  match registerAgent RegState.empty demoAsset demoOwner with
  | .error e => .error e
  | .ok s =>
    match setToken s demoAsset demoMint with
    | .error e => .error e
    | .ok s => unsetToken s demoAsset

def secondExecutive : Except RErr RegState :=
  match registerExecutive RegState.empty demoExec with
  | .error e => .error e
  | .ok s => registerExecutive s demoExec

/-- Delegate, execute once, revoke, then execute again. The inner result is the later execute. -/
def executeAfterRevoke : Except RErr (Except RErr Unit) :=
  match registerAgent RegState.empty demoAsset demoOwner with
  | .error e => .error e
  | .ok s =>
    match registerExecutive s demoExec with
    | .error e => .error e
    | .ok s =>
      match delegateExec s demoAsset demoExec demoOwner with
      | .error e => .error e
      | .ok s =>
        match executeAs s demoAsset demoExec with
        | .error e => .error e
        | .ok _ =>
          match revokeExec s demoAsset demoExec demoOwner with
          | .error e => .error e
          | .ok s => .ok (executeAs s demoAsset demoExec)

def delegateThenExecute : Except RErr Unit :=
  match registerAgent RegState.empty demoAsset demoOwner with
  | .error e => .error e
  | .ok s =>
    match registerExecutive s demoExec with
    | .error e => .error e
    | .ok s =>
      match delegateExec s demoAsset demoExec demoOwner with
      | .error e => .error e
      | .ok s => executeAs s demoAsset demoExec

end Metaplex.Registry
