/-
# Metaplex Core slice

The part of Core this repo uses for proof certificates and agent execute:

* an asset that may sit in a collection
* a Royalties plugin (basis points, creators, program allowlist)
* asset-level royalties override collection-level royalties
* the asset-signer PDA, seeds `mpl-core-execute` and the asset

This is a kernel-checked model of that slice. It is not a deployment of the
live Core program, and it does not target that program's id.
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

structure CoreAsset where
  address : Addr
  owner : Addr
  collection : Option Addr
  /-- `some` is an asset-level Royalties plugin. It overrides the collection. -/
  royalties : Option Royalties
  deriving DecidableEq, Repr

structure CoreCollection where
  address : Addr
  royalties : Option Royalties
  deriving DecidableEq, Repr

inductive Xfer where
  | ok
  | rejected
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

/-! Concrete plugin used by the standalone Core theorems. -/

def allowProgram : Addr := List.replicate 32 0xA1
def outsiderProgram : Addr := List.replicate 32 0xDE
def sampleOwner : Addr := List.replicate 32 0x11
def creatorClawd : Addr := List.replicate 32 0xC1
def creatorProver : Addr := List.replicate 32 0xC2
def collectionCreator : Addr := List.replicate 32 0xCC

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
    royalties := some collectionRoyalties }

def assetWithRoyalties : CoreAsset :=
  { address := sampleAssetAddr
    owner := sampleOwner
    collection := some sampleCollectionAddr
    royalties := some assetRoyalties }

def assetWithoutRoyalties : CoreAsset :=
  { assetWithRoyalties with royalties := none }

end Metaplex.Core
