import Lean
import Metaplex.Core
import Metaplex.Registry
import Metaplex.Winternitz

/-! Quick sanity checks for the Metaplex slice. Everything here is closed by
    `decide`/`rfl` on concrete data, so a broken definition fails fast before
    anyone looks at the general theorems. -/

def seed : List Nat := "mpl-core-execute".toList.map Char.toNat
theorem seed_ok : seed = [0x6d, 0x70, 0x6c, 0x2d, 0x63, 0x6f, 0x72, 0x65, 0x2d, 0x65, 0x78, 0x65, 0x63, 0x75, 0x74, 0x65] := by decide
theorem str_ok : "AirdropInvariants" ++ "-x" = "AirdropInvariants-x" := by decide

namespace Metaplex.Smoke

open Metaplex

/-- The error of a failed step, `none` on success (`Except` has no `DecidableEq`). -/
def errOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

/-- The Core seed constant is the ASCII of `mpl-core-execute`. -/
example : Core.seedMplCoreExecute = seed := by decide

/-- Royalty gate on the sample asset: allowlisted program in, outsider out. -/
example : Core.transfer Core.assetWithRoyalties (some Core.sampleCollection) Core.allowProgram = .ok := by
  decide
example : Core.transfer Core.assetWithRoyalties (some Core.sampleCollection) Core.outsiderProgram =
    .rejected := by decide

/-- Collection authority can update the sample asset; the owner cannot. -/
example : (Core.updateAsset Core.assetWithRoyalties (some Core.sampleCollection)
    Core.collectionAuthority "u").toBool = true := by decide
example : (Core.updateAsset Core.assetWithRoyalties (some Core.sampleCollection)
    Core.sampleOwner "u").toBool = false := by decide

/-- Mint-and-register a fresh agent into the sample collection, then a second
    registration of the same asset fails. -/
def regOnce : Except Registry.RErr Registry.RegState :=
  Registry.mintAndRegister Registry.RegState.empty Core.sampleAssetAddr Core.sampleOwner
    (some Core.sampleCollection) Core.collectionAuthority "https://example.com/agent.json"

example : regOnce.toBool = true := by decide
example : errOf (match regOnce with
    | .ok s => Registry.mintAndRegister s Core.sampleAssetAddr Core.sampleOwner
        (some Core.sampleCollection) Core.collectionAuthority "https://example.com/agent.json"
    | .error e => .error e) = some .duplicateIdentity := by decide

/-- A non-authority cannot register. -/
example : errOf (Registry.mintAndRegister Registry.RegState.empty Core.sampleAssetAddr
    Core.sampleOwner (some Core.sampleCollection) Core.sampleOwner
    "https://example.com/agent.json") = some .notAuthority := by decide

/-- Winternitz: honest fund move verifies, replay is rejected, Ed25519-shaped blob rejected. -/
example : (Winternitz.moveFunds Winternitz.startAgent (Winternitz.toPublic Winternitz.keyFund)
    Winternitz.fundSig Winternitz.fundAmount Winternitz.fundDest).toBool = true := by decide
example : errOf (match Winternitz.moveFunds Winternitz.startAgent (Winternitz.toPublic Winternitz.keyFund)
      Winternitz.fundSig Winternitz.fundAmount Winternitz.fundDest with
    | .ok a => Winternitz.moveFunds a (Winternitz.toPublic Winternitz.keyFund)
        Winternitz.fundSig Winternitz.fundAmount Winternitz.fundDest
    | .error e => .error e) = some .consumed := by decide
example : errOf (Winternitz.moveFunds Winternitz.startAgent (Winternitz.toPublic Winternitz.keyFund)
    Winternitz.ed25519SigShape Winternitz.fundAmount Winternitz.fundDest) = some .badSig := by
  decide

end Metaplex.Smoke

/-! Trust audit: the headline theorems use only Lean's standard axioms. -/
#print axioms Metaplex.Core.transferAsset_requires_owner
#print axioms Metaplex.Registry.step_preserves_Inv
#print axioms Metaplex.Registry.step_preserves_token
#print axioms Metaplex.Registry.reachable_unique_identity
#print axioms Metaplex.Winternitz.verify_sign_correct
#print axioms Metaplex.Winternitz.checksum_domination
#print axioms Metaplex.Winternitz.forgery_needs_chain_preimage
