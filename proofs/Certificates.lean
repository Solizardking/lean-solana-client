import Metaplex.Certificates

/-
One Core certificate per proof in the set. Creator shares sum to 100,
allowlisted transfers pass, outsiders are rejected, and asset royalties
override the collection plugin.
-/

namespace Certificates

open Metaplex.Certificates
open Metaplex.Core

theorem one_certificate_per_proof :
    certificates.map (·.proofId) = proofSet ∧
    certificates.length = proofSet.length := by
  decide

theorem certificate_creator_shares_sum_100 :
    certificates.all (fun c => sharesSum c.royalties.creators == 100) = true := by
  decide

theorem certificate_transfer_allowlist :
    certificates.all (fun c =>
      transfer (certificateCoreAsset c) (some (certificateCollection c)) allowProgram == .ok) = true := by
  decide

theorem certificate_transfer_outsider_rejected :
    certificates.all (fun c =>
      transfer (certificateCoreAsset c) (some (certificateCollection c)) outsiderProgram == .rejected) = true := by
  decide

theorem certificate_asset_overrides_collection :
    certificates.all (fun c =>
      match effectiveRoyalties (certificateCoreAsset c) (some (certificateCollection c)) with
      | some r =>
          r.basisPoints == c.royalties.basisPoints &&
          r.basisPoints != c.collectionRoyalties.basisPoints &&
          r.creators == c.royalties.creators
      | none => false) = true := by
  decide

theorem certificate_assets_distinct :
    (certificates.map (·.asset)).all (fun a => (certificates.map (·.asset)).count a == 1) = true := by
  decide

end Certificates
