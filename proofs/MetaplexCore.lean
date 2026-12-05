import Metaplex.Core

/-
Kernel checks for the Metaplex Core slice: asset-signer seeds, allowlist
enforcement, and asset royalties overriding collection royalties.
-/

namespace MetaplexCore

open Metaplex.Core

theorem asset_signer_pda_seeds (asset : Addr) :
    seedMplCoreExecute = ("mpl-core-execute".toList.map Char.toNat) ∧
    assetSignerPda asset = seedMplCoreExecute ++ asset := by
  constructor
  · decide
  · rfl

theorem allowlisted_transfer_ok :
    transfer assetWithRoyalties (some sampleCollection) allowProgram = .ok := by
  decide

theorem outsider_transfer_rejected :
    transfer assetWithRoyalties (some sampleCollection) outsiderProgram = .rejected := by
  decide

theorem asset_royalties_override_collection :
    effectiveRoyalties assetWithRoyalties (some sampleCollection) = some assetRoyalties ∧
    assetRoyalties.basisPoints ≠ collectionRoyalties.basisPoints ∧
    sharesSum assetRoyalties.creators = 100 := by
  decide

theorem collection_royalties_when_asset_plugin_absent :
    effectiveRoyalties assetWithoutRoyalties (some sampleCollection) = some collectionRoyalties ∧
    sharesSum collectionRoyalties.creators = 100 := by
  decide

end MetaplexCore
