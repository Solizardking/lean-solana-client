/-
# Metaplex Core slice

The part of MPL Core this repo uses for proof certificates and agent execute:

* an asset with an owner, an update authority, and an optional collection
* a Royalties plugin (basis points, creators, program allowlist)
* asset-level royalties override collection-level royalties
* a FreezeDelegate-style `frozen` flag that blocks transfers
* the asset-signer PDA, seeds `mpl-core-execute` and the asset
* owner-signed `transferAsset` and update-authority-signed `updateAsset`

This is a kernel-checked model of that slice. It is not a deployment of the
live Core program, and it does not target that program's id. PDA derivation
is modelled as seed concatenation (no SHA-256, no bump search, no off-curve
check); the theorems about PDAs are about seed layout only.

Fields added after the first version (`updateAuthority`, `frozen`, `uri`) carry
defaults so older literals still elaborate. The defaults are fail-closed:
`updateAuthority := .none` is an immutable asset, and a collection whose
`updateAuthority` is `none` authorizes nobody.
-/

namespace Metaplex.Core

abbrev Addr := List Nat

/-- ASCII bytes of the asset-signer seed `mpl-core-execute`. -/
def seedMplCoreExecute : Addr :=
  [0x6d, 0x70, 0x6c, 0x2d, 0x63, 0x6f, 0x72, 0x65, 0x2d,
   0x65, 0x78, 0x65, 0x63, 0x75, 0x74, 0x65]

/-- Asset signer derived from seeds `mpl-core-execute` and the asset. -/
def assetSignerPda (asset : Addr) : Addr :=
  seedMplCoreExecute ++ asset

structure Creator where
  address : Addr
  percentage : Nat
  deriving DecidableEq, Repr

structure Royalties where
  basisPoints : Nat
  creators : List Creator
  /-- Programs allowed to invoke a transfer. Everyone else is rejected. -/
  ruleSet : List Addr
  deriving DecidableEq, Repr

/-- MPL Core `UpdateAuthority`: none (immutable), a plain address, or the
    collection (whose own update authority then signs). -/
inductive UpdateAuthority where
  | none
  | address (a : Addr)
  | collection (c : Addr)
  deriving DecidableEq, Repr

structure CoreAsset where
  address : Addr
  owner : Addr
  collection : Option Addr
  /-- `some` is an asset-level Royalties plugin. It overrides the collection. -/
  royalties : Option Royalties
  updateAuthority : UpdateAuthority := .none
  /-- FreezeDelegate plugin state. A frozen asset cannot be transferred. -/
  frozen : Bool := false
  uri : String := ""
  deriving DecidableEq, Repr

structure CoreCollection where
  address : Addr
  royalties : Option Royalties
  /-- `none` authorizes nobody (fail-closed default). -/
  updateAuthority : Option Addr := none
  deriving DecidableEq, Repr

inductive Xfer where
  | ok
  | rejected
  deriving DecidableEq, Repr

inductive CoreErr where
  | notOwner
  | frozen
  | royaltyRuleRejected
  | collectionMismatch
  | notUpdateAuthority
  | immutable
  deriving DecidableEq, Repr

def sharesSum (creators : List Creator) : Nat :=
  creators.foldl (init := 0) fun s c => s + c.percentage

def royaltiesWellFormed (r : Royalties) : Bool :=
  sharesSum r.creators == 100

/-- Asset plugin wins when it is present. Otherwise the collection plugin is used. -/
def effectiveRoyalties (asset : CoreAsset) (collection : Option CoreCollection) : Option Royalties :=
  match asset.royalties with
  | some r => some r
  | none =>
    match collection with
    | some c => c.royalties
    | none => none

def programAllowlisted (r : Royalties) (program : Addr) : Bool :=
  r.ruleSet.any fun p => p == program

/-- Transfer invoked by `program`. The effective royalties rule set is enforced.
    Ill-formed creator shares reject the transfer. A missing plugin does not. -/
def transfer (asset : CoreAsset) (collection : Option CoreCollection) (program : Addr) : Xfer :=
  match effectiveRoyalties asset collection with
  | none => .ok
  | some r =>
    if !royaltiesWellFormed r then .rejected
    else if programAllowlisted r program then .ok
    else .rejected

/-- The collection account passed alongside an asset must be the asset's collection. -/
def collectionMatches (asset : CoreAsset) (collection : Option CoreCollection) : Bool :=
  asset.collection == collection.map (·.address)

/-- Owner-signed transfer through `program`. Check order: collection account,
    owner signature, frozen, royalties rule set. Only `owner` changes. -/
def transferAsset (asset : CoreAsset) (collection : Option CoreCollection)
    (signer program newOwner : Addr) : Except CoreErr CoreAsset :=
  if !collectionMatches asset collection then .error .collectionMismatch
  else if signer != asset.owner then .error .notOwner
  else if asset.frozen then .error .frozen
  else match transfer asset collection program with
    | .rejected => .error .royaltyRuleRejected
    | .ok => .ok { asset with owner := newOwner }

/-- Who may sign an update. `none` means nobody (immutable, or a collection
    without a recorded authority, or a collection account that does not match). -/
def updateSigner (asset : CoreAsset) (collection : Option CoreCollection) : Option Addr :=
  match asset.updateAuthority with
  | .none => none
  | .address a => some a
  | .collection c =>
    match collection with
    | some col => if col.address == c then col.updateAuthority else none
    | none => none

/-- Update-authority-signed metadata update. Owner, address, collection,
    frozen state and update authority are untouched; only `uri` changes. -/
def updateAsset (asset : CoreAsset) (collection : Option CoreCollection)
    (signer : Addr) (newUri : String) : Except CoreErr CoreAsset :=
  if asset.updateAuthority = .none then .error .immutable
  else if updateSigner asset collection != some signer then .error .notUpdateAuthority
  else .ok { asset with uri := newUri }

/-! ## Theorems (all proved; no `sorry` in this file) -/

/-- PDA seed layout is injective in the asset: distinct assets get distinct
    asset-signer seeds. -/
theorem assetSignerPda_injective {a b : Addr} (h : assetSignerPda a = assetSignerPda b) :
    a = b := by
  unfold assetSignerPda at h
  exact List.append_cancel_left h

/-- An asset-level Royalties plugin always wins over the collection's. -/
theorem effectiveRoyalties_asset_override (asset : CoreAsset) (col : Option CoreCollection)
    (r : Royalties) (h : asset.royalties = some r) :
    effectiveRoyalties asset col = some r := by
  simp [effectiveRoyalties, h]

/-- Without an asset-level plugin, the collection's plugin (if any) applies. -/
theorem effectiveRoyalties_fallback (asset : CoreAsset) (col : Option CoreCollection)
    (h : asset.royalties = none) :
    effectiveRoyalties asset col = col.bind (·.royalties) := by
  cases col <;> simp [effectiveRoyalties, h]

/-- Exact characterization of the royalty gate. -/
theorem transfer_ok_iff (asset : CoreAsset) (col : Option CoreCollection) (program : Addr) :
    transfer asset col program = .ok ↔
      effectiveRoyalties asset col = none ∨
      ∃ r, effectiveRoyalties asset col = some r ∧
        royaltiesWellFormed r = true ∧ programAllowlisted r program = true := by
  unfold transfer
  cases effectiveRoyalties asset col with
  | none => simp
  | some r =>
    cases hw : royaltiesWellFormed r <;> cases hp : programAllowlisted r program <;> simp [hw, hp]

/-- A program outside the effective rule set can never move the asset. -/
theorem transfer_outsider_rejected (asset : CoreAsset) (col : Option CoreCollection)
    (program : Addr) (r : Royalties) (hr : effectiveRoyalties asset col = some r)
    (hp : program ∉ r.ruleSet) :
    transfer asset col program = .rejected := by
  have : programAllowlisted r program = false := by
    simp [programAllowlisted]
    intro x hx heq
    exact hp (heq ▸ hx)
  unfold transfer
  rw [hr]
  cases royaltiesWellFormed r <;> simp [this]

/-- Only the current owner can transfer. -/
theorem transferAsset_requires_owner {asset a' : CoreAsset} {col signer program newOwner}
    (h : transferAsset asset col signer program newOwner = .ok a') : signer = asset.owner := by
  unfold transferAsset at h
  by_cases hs : signer = asset.owner
  · exact hs
  · simp [hs] at h
    split at h <;> simp_all

/-- A frozen asset never transfers, whoever signs. -/
theorem transferAsset_frozen_rejected (asset : CoreAsset) (col signer program newOwner)
    (hf : asset.frozen = true) :
    ∀ a', transferAsset asset col signer program newOwner ≠ .ok a' := by
  intro a' h
  unfold transferAsset at h
  by_cases hs : signer = asset.owner <;> by_cases hc : collectionMatches asset col = true <;>
    simp_all

/-- A successful transfer also passed the royalty gate and the collection check. -/
theorem transferAsset_respects_royalties {asset a' : CoreAsset} {col signer program newOwner}
    (h : transferAsset asset col signer program newOwner = .ok a') :
    transfer asset col program = .ok ∧ collectionMatches asset col = true := by
  unfold transferAsset at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hc _ _
  split at h
  · simp at h
  · rename_i hx; exact ⟨hx, by simpa using hc⟩

/-- Transfer changes the owner and nothing else. -/
theorem transferAsset_effect {asset a' : CoreAsset} {col signer program newOwner}
    (h : transferAsset asset col signer program newOwner = .ok a') :
    a' = { asset with owner := newOwner } := by
  unfold transferAsset at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · simp at h; exact h.symm

/-- An immutable asset (`UpdateAuthority.none`) can never be updated. -/
theorem updateAsset_immutable (asset : CoreAsset) (col signer uri)
    (h : asset.updateAuthority = .none) :
    updateAsset asset col signer uri = .error .immutable := by
  simp [updateAsset, h]

/-- Only the resolved update authority can update. -/
theorem updateAsset_requires_authority {asset a' : CoreAsset} {col signer uri}
    (h : updateAsset asset col signer uri = .ok a') :
    updateSigner asset col = some signer := by
  unfold updateAsset at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i h2; simpa using h2

/-- Updates never change the owner, collection, freeze state or update authority. -/
theorem updateAsset_preserves_control {asset a' : CoreAsset} {col signer uri}
    (h : updateAsset asset col signer uri = .ok a') :
    a'.owner = asset.owner ∧ a'.collection = asset.collection ∧
    a'.frozen = asset.frozen ∧ a'.updateAuthority = asset.updateAuthority ∧
    a'.address = asset.address := by
  unfold updateAsset at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp at h; subst h; simp

/-- The owner is not, as such, an update authority: an owner who is not the
    resolved update signer cannot update. -/
theorem owner_cannot_update_unless_authority (asset : CoreAsset) (col uri)
    (h : updateSigner asset col ≠ some asset.owner) :
    ∀ a', updateAsset asset col asset.owner uri ≠ .ok a' := by
  intro a' hu
  exact h (updateAsset_requires_authority hu)

/-! Concrete plugin used by the standalone Core theorems. -/

def allowProgram : Addr := List.replicate 32 0xA1
def outsiderProgram : Addr := List.replicate 32 0xDE
def sampleOwner : Addr := List.replicate 32 0x11
def creatorClawd : Addr := List.replicate 32 0xC1
def creatorProver : Addr := List.replicate 32 0xC2
def collectionCreator : Addr := List.replicate 32 0xCC
def collectionAuthority : Addr := List.replicate 32 0xCA

def assetRoyalties : Royalties :=
  { basisPoints := 500
    creators := [⟨creatorClawd, 70⟩, ⟨creatorProver, 30⟩]
    ruleSet := [allowProgram] }

def collectionRoyalties : Royalties :=
  { basisPoints := 100
    creators := [⟨collectionCreator, 100⟩]
    ruleSet := [allowProgram] }

def sampleCollectionAddr : Addr := List.replicate 32 0xC0
def sampleAssetAddr : Addr := List.replicate 32 0xA5

def sampleCollection : CoreCollection :=
  { address := sampleCollectionAddr
    royalties := some collectionRoyalties
    updateAuthority := some collectionAuthority }

def assetWithRoyalties : CoreAsset :=
  { address := sampleAssetAddr
    owner := sampleOwner
    collection := some sampleCollectionAddr
    royalties := some assetRoyalties
    updateAuthority := .collection sampleCollectionAddr }

def assetWithoutRoyalties : CoreAsset :=
  { assetWithRoyalties with royalties := none }

end Metaplex.Core
