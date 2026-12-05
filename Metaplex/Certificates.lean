/-
# One Core certificate per kernel-checked proof

The certificate set is the existing modules under `proofs/` plus the theorems
added for this goal. Each entry is a distinct Core asset in one collection,
with an asset-level Royalties plugin (creators sum to 100, program allowlist).
-/

import Metaplex.Core

namespace Metaplex.Certificates

open Metaplex.Core

/-- Existing proof modules, then the theorems added for this goal. -/
def proofSet : List String := [
  "AirdropInvariants",
  "AmmInvariants",
  "PerpsInvariants",
  "SwapInvariants",
  "WireShims",
  "X402Invariants",
  "asset_signer_pda_seeds",
  "allowlisted_transfer_ok",
  "outsider_transfer_rejected",
  "asset_royalties_override_collection",
  "collection_royalties_when_asset_plugin_absent",
  "register_token_slot_empty",
  "second_set_token_rejected",
  "unset_token_rejected",
  "second_executive_rejected",
  "revoke_blocks_execute",
  "identity_pda_seeds",
  "executive_pda_seeds",
  "delegate_execute_ok",
  "winternitz_fund_and_action",
  "winternitz_replay_rejected",
  "winternitz_second_message_rejected",
  "winternitz_fresh_key_once",
  "winternitz_rejects_ed25519_shape",
  "winternitz_bad_signature_rejected",
  "winternitz_fund_move_leaves_token_unset",
  "one_certificate_per_proof",
  "certificate_creator_shares_sum_100",
  "certificate_transfer_allowlist",
  "certificate_transfer_outsider_rejected",
  "certificate_asset_overrides_collection",
  "certificate_assets_distinct"
]

def proofCollection : Addr := List.replicate 32 0xC0

def certificateBps (i : Nat) : Nat :=
  400 + (i % 5) * 50

def certAsset (i : Nat) : Addr :=
  [0xCE, 0x27, i] ++ List.replicate 29 0

def assetLevelRoyalties (i : Nat) : Royalties :=
  { basisPoints := certificateBps i
    creators := [⟨creatorClawd, 70⟩, ⟨creatorProver, 30⟩]
    ruleSet := [allowProgram] }

def collectionLevelRoyalties : Royalties :=
  { basisPoints := 100
    creators := [⟨collectionCreator, 100⟩]
    ruleSet := [allowProgram] }

structure Certificate where
  proofId : String
  index : Nat
  asset : Addr
  collection : Addr
  royalties : Royalties
  collectionRoyalties : Royalties
  deriving DecidableEq, Repr

def mkCertificate (i : Nat) (proofId : String) : Certificate :=
  { proofId
    index := i
    asset := certAsset i
    collection := proofCollection
    royalties := assetLevelRoyalties i
    collectionRoyalties := collectionLevelRoyalties }

def certificates : List Certificate :=
  (List.range proofSet.length).map fun i =>
    mkCertificate i (proofSet.getD i "")

def certificateCoreAsset (c : Certificate) : CoreAsset :=
  { address := c.asset
    owner := sampleOwner
    collection := some c.collection
    royalties := some c.royalties }

def certificateCollection (c : Certificate) : CoreCollection :=
  { address := c.collection
    royalties := some c.collectionRoyalties }

def creatorLabel (address : Addr) : String :=
  if address == creatorClawd then "clawd"
  else if address == creatorProver then "prover"
  else if address == collectionCreator then "collection"
  else "other"

end Metaplex.Certificates
