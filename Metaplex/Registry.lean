import Metaplex.Core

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

`registerIdentityV1` models the live Agent Identity program's instruction
(program `1DREGFgysWYxLnRnKQnwrxnJQeSMk2HmGaC6whw2B2p`, docs checked
2026-12-04): one registration per asset, the asset's collection account must
match, the signing `authority` must be the collection's update authority (or
the asset's own address update authority when it has no collection), and the
identity stores the `agentRegistrationUri`. `mintAndRegister` is Core create
followed by `registerIdentityV1` in one step.

The ERC-8004 registration document lives off-chain at that URI. The program
never reads it, so `Erc8004Doc.wellFormed` / `docBindsTo` are client-side
checks; nothing here proves that the hosted JSON matches the on-chain record.

Not modelled: rent, account sizes (AgentIdentityV1 is 40 bytes), the
AgentIdentity plugin's lifecycle hooks on Transfer/Update/Execute, and CPI
into MPL Core (assumed to succeed when its own checks pass).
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
  | collectionMismatch
  | notAuthority
  | emptyUri
  deriving DecidableEq, Repr

structure Identity where
  asset : Addr
  owner : Addr
  token : Option Addr
  /-- `agentRegistrationUri` stored by `registerIdentityV1`. -/
  uri : String := ""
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
/-! ## registerIdentityV1 and mint-and-register -/

open Metaplex.Core (CoreAsset CoreCollection UpdateAuthority)

/-- The signer `registerIdentityV1` demands: the collection's update authority
    when the asset sits in a collection, otherwise the asset's own address
    update authority. `none` means nobody can register (fail-closed). -/
def registrationAuthority (asset : CoreAsset) (col : Option CoreCollection) : Option Addr :=
  match col with
  | some c => c.updateAuthority
  | none =>
    match asset.updateAuthority with
    | .address a => some a
    | _ => none

/-- `RegisterIdentityV1`. Check order: already registered, collection account,
    authority signature, non-empty URI. The identity records the asset's
    current owner and the URI; the token slot starts empty. -/
def registerIdentityV1 (s : RegState) (asset : CoreAsset) (col : Option CoreCollection)
    (authority : Addr) (uri : String) : Except RErr RegState :=
  if s.identities.any fun i => i.asset == asset.address then .error .duplicateIdentity
  else if !Metaplex.Core.collectionMatches asset col then .error .collectionMismatch
  else if registrationAuthority asset col != some authority then .error .notAuthority
  else if uri.isEmpty then .error .emptyUri
  else .ok { s with identities := s.identities ++
    [{ asset := asset.address, owner := asset.owner, token := none, uri }] }

/-- The Core asset that `mintAndRegister` creates. Its update authority is the
    collection when there is one, else the `authority` address. -/
def mintedAsset (assetAddr owner : Addr) (col : Option CoreCollection) (authority : Addr)
    (uri : String) : CoreAsset :=
  { address := assetAddr, owner, collection := col.map (·.address), royalties := none,
    updateAuthority := match col with
      | some c => .collection c.address
      | none => .address authority,
    uri }

/-- Core `create` followed by `registerIdentityV1`, all or nothing. -/
def mintAndRegister (s : RegState) (assetAddr owner : Addr) (col : Option CoreCollection)
    (authority : Addr) (uri : String) : Except RErr RegState :=
  registerIdentityV1 s (mintedAsset assetAddr owner col authority uri) col authority uri

/-! ## ERC-8004 registration document (off-chain, client-side checks) -/

def erc8004Type : String := "https://eips.ethereum.org/EIPS/eip-8004#registration-v1"
def metaplexRegistryId : String := "solana:101:metaplex"

structure Service8004 where
  name : String
  endpoint : String
  version : Option String := none
  deriving DecidableEq, Repr

structure Registration8004 where
  agentId : String
  agentRegistry : String
  deriving DecidableEq, Repr

structure Erc8004Doc where
  type : String
  name : String
  description : String
  image : String
  services : List Service8004 := []
  active : Option Bool := none
  registrations : List Registration8004 := []
  supportedTrust : List String := []
  deriving DecidableEq, Repr

/-- Required fields present, schema id exact, every service has a name and an
    endpoint, every registration names the Metaplex registry. -/
def Erc8004Doc.wellFormed (d : Erc8004Doc) : Bool :=
  d.type == erc8004Type && !d.name.isEmpty && !d.description.isEmpty && !d.image.isEmpty &&
  d.services.all (fun sv => !sv.name.isEmpty && !sv.endpoint.isEmpty) &&
  d.registrations.all (fun r => r.agentRegistry == metaplexRegistryId && !r.agentId.isEmpty)

/-- The document points back at `agentId` (the asset's base58 address). -/
def docBindsTo (d : Erc8004Doc) (agentId : String) : Bool :=
  d.registrations.any fun r => r.agentId == agentId && r.agentRegistry == metaplexRegistryId

/-! ## Invariant -/

/-- Registry well-formedness: one identity per asset, one executive profile
    per authority, and every delegation points at a registered identity and an
    existing executive profile. -/
def Inv (s : RegState) : Prop :=
  (s.identities.map (·.asset)).Nodup ∧
  (s.executives.map (·.authority)).Nodup ∧
  ∀ d ∈ s.delegations,
    (∃ i ∈ s.identities, i.asset = d.asset) ∧ (∃ e ∈ s.executives, e.authority = d.authority)

/-- Every state-changing registry instruction. -/
inductive Op where
  | registerAgent (asset owner : Addr)
  | registerIdentityV1 (asset : CoreAsset) (col : Option CoreCollection) (authority : Addr)
      (uri : String)
  | registerExecutive (authority : Addr)
  | delegateExec (asset authority signer : Addr)
  | revokeExec (asset authority signer : Addr)
  | setToken (asset mint : Addr)
  | unsetToken (asset : Addr)

def step (s : RegState) : Op → Except RErr RegState
  | .registerAgent a o => registerAgent s a o
  | .registerIdentityV1 a c au u => registerIdentityV1 s a c au u
  | .registerExecutive au => registerExecutive s au
  | .delegateExec a au sg => delegateExec s a au sg
  | .revokeExec a au sg => revokeExec s a au sg
  | .setToken a m => setToken s a m
  | .unsetToken a => unsetToken s a

/-! ## Theorems -/

private theorem any_beq_false_not_mem {l : List Identity} {a : Addr}
    (h : (l.any fun i => i.asset == a) = false) : a ∉ l.map (·.asset) := by
  simp at h ⊢
  intro x hx heq
  exact h x hx heq

theorem findIdentity_isSome_iff (s : RegState) (a : Addr) :
    (findIdentity s a).isSome = s.identities.any (fun i => i.asset == a) := by
  unfold findIdentity
  generalize s.identities = l
  induction l with
  | nil => rfl
  | cons x xs ih => cases hx : (x.asset == a) <;> simp [hx, ih]

theorem findIdentity_spec {s : RegState} {a : Addr} {i : Identity}
    (h : findIdentity s a = some i) : i ∈ s.identities ∧ i.asset = a := by
  unfold findIdentity at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, by simpa using h2⟩

/-- No double registration (legacy entry point). -/
theorem registerAgent_no_double (s : RegState) (asset owner : Addr) (i : Identity)
    (h : findIdentity s asset = some i) :
    registerAgent s asset owner = .error .duplicateIdentity := by
  have : s.identities.any (fun i => i.asset == asset) = true := by
    rw [← findIdentity_isSome_iff, h]; rfl
  simp [registerAgent, this]

/-- No double registration: `registerIdentityV1` on a registered asset fails,
    whatever collection, authority or URI is supplied. -/
theorem registerIdentityV1_no_double (s : RegState) (asset : CoreAsset) col authority uri
    (i : Identity) (h : findIdentity s asset.address = some i) :
    registerIdentityV1 s asset col authority uri = .error .duplicateIdentity := by
  have : s.identities.any (fun i => i.asset == asset.address) = true := by
    rw [← findIdentity_isSome_iff, h]; rfl
  simp [registerIdentityV1, this]

/-- Registration succeeded only if the signer was the required authority and
    the collection account matched. -/
theorem registerIdentityV1_requires_authority {s s' : RegState} {asset : CoreAsset}
    {col authority uri} (h : registerIdentityV1 s asset col authority uri = .ok s') :
    registrationAuthority asset col = some authority ∧
    Metaplex.Core.collectionMatches asset col = true ∧ uri.isEmpty = false := by
  unfold registerIdentityV1 at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  rename_i _ h2 h3 h4
  refine ⟨by simpa using h3, by simpa using h2, by simpa using h4⟩

/-- After a successful registration the asset resolves to an identity that
    records the asset's owner, the URI, and an empty token slot. -/
theorem registerIdentityV1_binds {s s' : RegState} {asset : CoreAsset} {col authority uri}
    (h : registerIdentityV1 s asset col authority uri = .ok s') :
    findIdentity s' asset.address =
      some { asset := asset.address, owner := asset.owner, token := none, uri } := by
  unfold registerIdentityV1 at h
  split at h; · simp at h
  rename_i hfresh
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  simp at h; subst h
  have hn : s.identities.find? (fun i => i.asset == asset.address) = none := by
    simp at hfresh ⊢
    intro x hx heq; exact hfresh x hx heq
  simp [findIdentity, List.find?_append, hn]

/-- Registration only appends; existing identities are untouched. -/
theorem registerIdentityV1_extends {s s' : RegState} {asset : CoreAsset} {col authority uri}
    (h : registerIdentityV1 s asset col authority uri = .ok s') :
    ∃ i, s'.identities = s.identities ++ [i] ∧
      s'.executives = s.executives ∧ s'.delegations = s.delegations := by
  unfold registerIdentityV1 at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  simp at h; subst h
  exact ⟨_, rfl, rfl, rfl⟩

/-- Mint-and-register into a collection succeeds for a fresh asset address
    when the collection's update authority signs and the URI is non-empty. -/
theorem mintAndRegister_collection_ok (s : RegState) (assetAddr owner : Addr)
    (c : CoreCollection) (authority : Addr) (uri : String)
    (hfresh : findIdentity s assetAddr = none) (hauth : c.updateAuthority = some authority)
    (huri : uri.isEmpty = false) :
    ∃ s', mintAndRegister s assetAddr owner (some c) authority uri = .ok s' ∧
      findIdentity s' assetAddr = some { asset := assetAddr, owner, token := none, uri } := by
  have hany : s.identities.any (fun i => i.asset == assetAddr) = false := by
    have := findIdentity_isSome_iff s assetAddr
    rw [hfresh] at this; simpa using this.symm
  have hok : mintAndRegister s assetAddr owner (some c) authority uri =
      .ok { s with identities := s.identities ++
        [{ asset := assetAddr, owner, token := none, uri }] } := by
    simp [mintAndRegister, registerIdentityV1, mintedAsset, registrationAuthority,
      Metaplex.Core.collectionMatches, hauth, huri]
    simpa using hany
  refine ⟨_, hok, ?_⟩
  have := registerIdentityV1_binds (s := s) hok
  simpa [mintedAsset] using this

/-- Only the asset owner delegates, and only to an existing executive profile. -/
theorem delegateExec_requires_owner {s s' : RegState} {asset authority signer : Addr}
    (h : delegateExec s asset authority signer = .ok s') :
    (∃ i, findIdentity s asset = some i ∧ i.owner = signer) ∧
    s.executives.any (fun e => e.authority == authority) = true := by
  unfold delegateExec at h
  split at h
  · simp at h
  · rename_i i hi
    split at h; · simp at h
    rename_i hown
    split at h; · simp at h
    rename_i hex
    exact ⟨⟨i, hi, by simpa using hown⟩, by simpa using hex⟩

/-- Execution is allowed exactly when a delegation record exists. -/
theorem executeAs_ok_iff (s : RegState) (asset authority : Addr) :
    executeAs s asset authority = .ok () ↔
      s.delegations.any (fun d => d.asset == asset && d.authority == authority) = true := by
  unfold executeAs
  split <;> simp_all

/-- After a successful revoke, that executive can no longer execute for the asset. -/
theorem revokeExec_blocks_execute {s s' : RegState} {asset authority signer : Addr}
    (h : revokeExec s asset authority signer = .ok s') :
    executeAs s' asset authority = .error .notDelegated := by
  unfold revokeExec at h
  split at h; · simp at h
  split at h
  · simp at h
  · split at h; · simp at h
    simp at h; subst h
    simp [executeAs]
    intro x _ h1 h2
    rcases h1 with h | h <;> simp_all

/-- Revocation needs the owner's or the executive's own signature. -/
theorem revokeExec_requires_owner_or_exec {s s' : RegState} {asset authority signer : Addr}
    (h : revokeExec s asset authority signer = .ok s') :
    ∃ i, findIdentity s asset = some i ∧ (signer = i.owner ∨ signer = authority) := by
  unfold revokeExec at h
  split at h; · simp at h
  split at h
  · simp at h
  · rename_i i hi
    split at h; · simp at h
    rename_i hs
    refine ⟨i, hi, ?_⟩
    by_cases h1 : signer = i.owner
    · exact Or.inl h1
    · right; simpa [h1] using hs

/-- Set-once: an identity whose token is set rejects every further `setToken`. -/
theorem setToken_once (s : RegState) (asset m m' : Addr)
    (h : tokenOf s asset = some (some m)) :
    setToken s asset m' = .error .tokenAlreadySet := by
  unfold tokenOf at h
  unfold setToken
  cases hf : findIdentity s asset with
  | none => simp [hf] at h
  | some i =>
    simp [hf] at h
    simp [h]

/-- There is no successful unset. -/
theorem unsetToken_never_ok (s : RegState) (asset : Addr) :
    ∀ s', unsetToken s asset ≠ .ok s' := by
  intro s' h
  unfold unsetToken at h
  split at h
  · simp at h
  · split at h <;> simp at h

/-- Executive profiles are unique per authority. -/
theorem registerExecutive_no_double (s : RegState) (authority : Addr)
    (h : s.executives.any (fun e => e.authority == authority) = true) :
    registerExecutive s authority = .error .duplicateExecutive := by
  simp [registerExecutive, h]

theorem Inv_empty : Inv RegState.empty := by
  simp [Inv, RegState.empty]

private theorem nodup_snoc {l : List Addr} {a : Addr} (hl : l.Nodup) (ha : a ∉ l) :
    (l ++ [a]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hl, by simp, ?_⟩
  intro x hx y hy
  simp at hy; subst hy
  intro e; exact ha (e ▸ hx)

private theorem fresh_not_mem {l : List Identity} {a : Addr}
    (hf : ¬(l.any fun i => i.asset == a) = true) : a ∉ l.map (·.asset) :=
  any_beq_false_not_mem (Bool.eq_false_iff.mpr hf)

private theorem Inv_snoc_identity {s : RegState} {x : Identity} (hinv : Inv s)
    (hf : x.asset ∉ s.identities.map (·.asset)) :
    Inv { s with identities := s.identities ++ [x] } := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨?_, h2, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    exact nodup_snoc h1 hf
  · intro d hd
    obtain ⟨⟨i, hi, he⟩, hex⟩ := h3 d hd
    exact ⟨⟨i, by simp [hi], he⟩, hex⟩

theorem registerAgent_Inv {s s' : RegState} {asset owner : Addr} (hinv : Inv s)
    (h : registerAgent s asset owner = .ok s') : Inv s' := by
  unfold registerAgent at h
  split at h; · simp at h
  rename_i hf
  cases h
  exact Inv_snoc_identity hinv (fresh_not_mem hf)

theorem registerIdentityV1_Inv {s s' : RegState} {asset : CoreAsset} {col authority uri}
    (hinv : Inv s) (h : registerIdentityV1 s asset col authority uri = .ok s') : Inv s' := by
  unfold registerIdentityV1 at h
  split at h; · simp at h
  rename_i hf
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  cases h
  exact Inv_snoc_identity hinv (fresh_not_mem hf)

theorem registerExecutive_Inv {s s' : RegState} {authority : Addr} (hinv : Inv s)
    (h : registerExecutive s authority = .ok s') : Inv s' := by
  unfold registerExecutive at h
  split at h; · simp at h
  rename_i hf
  cases h
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨h1, ?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    apply nodup_snoc h2
    intro hm
    apply hf
    simp at hm ⊢
    obtain ⟨e, he, hea⟩ := hm
    exact ⟨e, he, hea⟩
  · intro d hd
    obtain ⟨hid, ⟨e, he, hea⟩⟩ := h3 d hd
    exact ⟨hid, ⟨e, by simp [he], hea⟩⟩

theorem delegateExec_Inv {s s' : RegState} {asset authority signer : Addr} (hinv : Inv s)
    (h : delegateExec s asset authority signer = .ok s') : Inv s' := by
  unfold delegateExec at h
  split at h
  · simp at h
  · rename_i i hi
    split at h; · simp at h
    split at h; · simp at h
    rename_i hex
    split at h
    · cases h; exact hinv
    · cases h
      obtain ⟨h1, h2, h3⟩ := hinv
      refine ⟨h1, h2, ?_⟩
      intro d hd
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with hd | hd
      · exact h3 d hd
      · subst hd
        obtain ⟨hm, ha⟩ := findIdentity_spec hi
        have hany : s.executives.any (fun e => e.authority == authority) = true := by
          simpa using hex
        obtain ⟨e, he, hea⟩ := List.any_eq_true.mp hany
        exact ⟨⟨i, hm, ha⟩, ⟨e, he, by simpa using hea⟩⟩

theorem revokeExec_Inv {s s' : RegState} {asset authority signer : Addr} (hinv : Inv s)
    (h : revokeExec s asset authority signer = .ok s') : Inv s' := by
  unfold revokeExec at h
  split at h; · simp at h
  split at h
  · simp at h
  · split at h; · simp at h
    cases h
    obtain ⟨h1, h2, h3⟩ := hinv
    exact ⟨h1, h2, fun d hd => h3 d (List.mem_filter.mp hd).1⟩

/-- The identity update `setToken` applies. It never changes an asset key. -/
def tokenUpdate (asset mint : Addr) (i : Identity) : Identity :=
  if i.asset == asset then { i with token := some mint } else i

theorem tokenUpdate_asset (asset mint : Addr) (i : Identity) :
    (tokenUpdate asset mint i).asset = i.asset := by
  unfold tokenUpdate; split <;> rfl

theorem setToken_shape {s s' : RegState} {asset mint : Addr}
    (h : setToken s asset mint = .ok s') :
    s' = { s with identities := s.identities.map (tokenUpdate asset mint) } := by
  unfold setToken at h
  split at h; · simp at h
  split at h; · simp at h
  cases h; rfl

theorem setToken_Inv {s s' : RegState} {asset mint : Addr} (hinv : Inv s)
    (h : setToken s asset mint = .ok s') : Inv s' := by
  rw [setToken_shape h]
  obtain ⟨h1, h2, h3⟩ := hinv
  have hmap : (s.identities.map (tokenUpdate asset mint)).map (·.asset) =
      s.identities.map (·.asset) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact tokenUpdate_asset asset mint i
  refine ⟨by simpa [hmap] using h1, h2, ?_⟩
  intro d hd
  obtain ⟨⟨i, hi, he⟩, hex⟩ := h3 d hd
  exact ⟨⟨tokenUpdate asset mint i, List.mem_map_of_mem hi, by rw [tokenUpdate_asset]; exact he⟩, hex⟩

/-- Every registry instruction preserves `Inv` (one identity per asset, one
    profile per authority, no dangling delegation). -/
theorem step_preserves_Inv (s s' : RegState) (op : Op) (hinv : Inv s)
    (h : step s op = .ok s') : Inv s' := by
  cases op with
  | registerAgent a o => exact registerAgent_Inv hinv h
  | registerIdentityV1 a c au u => exact registerIdentityV1_Inv hinv h
  | registerExecutive au => exact registerExecutive_Inv hinv h
  | delegateExec a au sg => exact delegateExec_Inv hinv h
  | revokeExec a au sg => exact revokeExec_Inv hinv h
  | setToken a m => exact setToken_Inv hinv h
  | unsetToken a => exact absurd h (unsetToken_never_ok s a s')

/-- Instructions that may write a token slot. -/
def Op.touchesToken : Op → Bool
  | .setToken .. => true
  | .unsetToken .. => true
  | _ => false

/-- Every instruction other than `setToken`/`unsetToken` leaves the identity
    table alone or appends one identity. -/
theorem step_identities_plain {s s' : RegState} {op : Op} (h : step s op = .ok s')
    (hop : op.touchesToken = false) :
    s'.identities = s.identities ∨ (∃ x, s'.identities = s.identities ++ [x]) := by
  cases op with
  | registerAgent a o =>
    simp only [step, registerAgent] at h
    split at h; · simp at h
    cases h; exact Or.inr ⟨_, rfl⟩
  | registerIdentityV1 a c au u =>
    obtain ⟨x, hx, _, _⟩ := registerIdentityV1_extends h
    exact Or.inr ⟨x, hx⟩
  | registerExecutive au =>
    simp only [step, registerExecutive] at h
    split at h; · simp at h
    cases h; exact Or.inl rfl
  | delegateExec a au sg =>
    simp only [step, delegateExec] at h
    split at h
    · simp at h
    · split at h; · simp at h
      split at h; · simp at h
      split at h
      · cases h; exact Or.inl rfl
      · cases h; exact Or.inl rfl
  | revokeExec a au sg =>
    simp only [step, revokeExec] at h
    split at h; · simp at h
    split at h
    · simp at h
    · split at h; · simp at h
      cases h; exact Or.inl rfl
  | setToken a m => simp [Op.touchesToken] at hop
  | unsetToken a => simp [Op.touchesToken] at hop

private theorem find_tokenUpdate (l : List Identity) (asset a mt : Addr) :
    Option.map (tokenUpdate a mt) (l.find? (fun i => i.asset == asset)) =
      (l.map (tokenUpdate a mt)).find? (fun i => i.asset == asset) := by
  rw [List.find?_map]
  have : ((fun i : Identity => i.asset == asset) ∘ tokenUpdate a mt) =
      (fun i : Identity => i.asset == asset) := by
    funext i; simp [Function.comp, tokenUpdate_asset]
  rw [this]

private theorem find_plain {s s' : RegState} {asset : Addr} {i : Identity}
    (hf : s.identities.find? (fun i => i.asset == asset) = some i)
    (hid : s'.identities = s.identities ∨ (∃ x, s'.identities = s.identities ++ [x])) :
    findIdentity s' asset = some i := by
  rcases hid with hid | ⟨x, hid⟩
  · simp [findIdentity, hid, hf]
  · simp [findIdentity, hid, List.find?_append, hf]

/-- Token permanence across the whole instruction set: once an asset's token
    is `some m`, every successful instruction leaves it `some m` (set-once,
    never unset, never replaced, never lost). Holds without `Inv`. -/
theorem step_preserves_token (s s' : RegState) (op : Op) (asset m : Addr)
    (ht : tokenOf s asset = some (some m)) (h : step s op = .ok s') :
    tokenOf s' asset = some (some m) := by
  unfold tokenOf at ht ⊢
  cases hf : findIdentity s asset with
  | none => simp [hf] at ht
  | some i =>
    simp [hf] at ht
    have hf' : s.identities.find? (fun i => i.asset == asset) = some i := hf
    have hia : i.asset = asset := (findIdentity_spec hf).2
    cases op with
    | setToken a' m' =>
      by_cases ha : a' = asset
      · subst ha
        have hr := setToken_once s a' m m' (by simp [tokenOf, hf, ht])
        simp only [step] at h; rw [hr] at h; simp at h
      · simp only [step] at h
        rw [setToken_shape h]
        have := find_tokenUpdate s.identities asset a' m'
        rw [hf'] at this
        simp only [findIdentity]
        rw [← this]
        have hne : (i.asset == a') = false := by simp [hia, Ne.symm ha]
        simp [tokenUpdate, hne, ht]
    | unsetToken a => exact absurd h (unsetToken_never_ok s a s')
    | registerAgent a o => simp [find_plain hf' (step_identities_plain h rfl), ht]
    | registerIdentityV1 a c au u => simp [find_plain hf' (step_identities_plain h rfl), ht]
    | registerExecutive au => simp [find_plain hf' (step_identities_plain h rfl), ht]
    | delegateExec a au sg => simp [find_plain hf' (step_identities_plain h rfl), ht]
    | revokeExec a au sg => simp [find_plain hf' (step_identities_plain h rfl), ht]

/-- The three ways an instruction can touch the identity table. -/
theorem step_identities {s s' : RegState} {op : Op} (h : step s op = .ok s') :
    s'.identities = s.identities ∨ (∃ x, s'.identities = s.identities ++ [x]) ∨
    (∃ a mt, s'.identities = s.identities.map (tokenUpdate a mt)) := by
  cases hop : op.touchesToken
  · rcases step_identities_plain h hop with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · cases op with
    | setToken a m =>
      simp only [step] at h
      rw [setToken_shape h]; exact Or.inr (Or.inr ⟨a, m, rfl⟩)
    | unsetToken a => exact absurd h (unsetToken_never_ok s a s')
    | _ => simp [Op.touchesToken] at hop

/-- An identity's recorded owner and URI never change after registration,
    under any instruction. Holds without `Inv`. -/
theorem step_preserves_identity_binding (s s' : RegState) (op : Op) (asset : Addr)
    (i : Identity) (hi : findIdentity s asset = some i) (h : step s op = .ok s') :
    ∃ i', findIdentity s' asset = some i' ∧ i'.owner = i.owner ∧ i'.uri = i.uri := by
  have hf' : s.identities.find? (fun i => i.asset == asset) = some i := hi
  rcases step_identities h with hid | ⟨x, hid⟩ | ⟨a, mt, hid⟩
  · exact ⟨i, by simp [findIdentity, hid, hf'], rfl, rfl⟩
  · exact ⟨i, by simp [findIdentity, hid, List.find?_append, hf'], rfl, rfl⟩
  · refine ⟨tokenUpdate a mt i, ?_, ?_, ?_⟩
    · have := find_tokenUpdate s.identities asset a mt
      rw [hf'] at this
      simp only [findIdentity, hid]
      rw [← this]; rfl
    · unfold tokenUpdate; split <;> rfl
    · unfold tokenUpdate; split <;> rfl

/-- States reachable from the empty registry by successful instructions. -/
inductive Reachable : RegState → Prop where
  | empty : Reachable RegState.empty
  | step {s s' : RegState} (op : Op) : Reachable s → step s op = .ok s' → Reachable s'

/-- Every reachable registry satisfies `Inv`: across any history there is at
    most one identity per asset and one executive profile per authority, and
    no delegation dangles. -/
theorem reachable_Inv {s : RegState} (h : Reachable s) : Inv s := by
  induction h with
  | empty => exact Inv_empty
  | step op _ hs ih => exact step_preserves_Inv _ _ op ih hs

private theorem nodup_map_unique (l : List Identity) (hnd : (l.map (·.asset)).Nodup) :
    ∀ i ∈ l, ∀ j ∈ l, i.asset = j.asset → i = j := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    obtain ⟨hx, hxs⟩ := hnd
    intro i hi j hj he
    simp only [List.mem_cons] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · rfl
    · exact absurd he.symm (hx j hj)
    · exact absurd he (hx i hi)
    · exact ih hxs i hi j hj he

/-- No double registration, stated over histories: in any reachable state two
    identity records for the same asset are the same record. -/
theorem reachable_unique_identity {s : RegState} (h : Reachable s) {i j : Identity}
    (hi : i ∈ s.identities) (hj : j ∈ s.identities) (he : i.asset = j.asset) : i = j :=
  nodup_map_unique _ (reachable_Inv h).1 i hi j hj he

/-! ## Sample registration document -/

def sampleDoc : Erc8004Doc :=
  { type := erc8004Type
    name := "percolator"
    description := "Official $CLAWD perps agent for percolator.tech"
    image := "https://percolator.tech/avatar.png"
    services := [{ name := "MCP", endpoint := "https://percolator.tech/mcp", version := some "2025-06-18" }]
    active := some true
    registrations := [{ agentId := "AgentAsset1111111111111111111111111111111111",
                        agentRegistry := metaplexRegistryId }]
    supportedTrust := ["reputation"] }

theorem sampleDoc_wellFormed : sampleDoc.wellFormed = true := by decide

theorem sampleDoc_binds : docBindsTo sampleDoc "AgentAsset1111111111111111111111111111111111" = true := by
  decide

end Metaplex.Registry
