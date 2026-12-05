import Metaplex.Registry

/-
Kernel checks for the Agent Registry slice: empty token on the p-token agent,
set-once, unset rejected, one executive profile per authority, delegate, and
revoke blocking a later execute.
-/

namespace AgentRegistry

open Metaplex.Registry

theorem register_token_slot_empty :
    (match pTokenRegistered with
      | .ok s => tokenOf s pTokenAsset
      | .error _ => none) = some none ∧
    pTokenAsset = ("p-token-agent".toList.map Char.toNat) ++ List.replicate 19 0 := by
  decide

theorem second_set_token_rejected :
    secondSetOnDemo = .error .tokenAlreadySet := by
  decide

theorem unset_token_rejected :
    unsetOnEmptyToken = .error .tokenUnset ∧
    unsetAfterSet = .error .tokenAlreadySet := by
  decide

theorem second_executive_rejected :
    secondExecutive = .error .duplicateExecutive := by
  decide

theorem revoke_blocks_execute :
    executeAfterRevoke = .ok (.error .notDelegated) := by
  decide

theorem identity_pda_seeds (asset : Addr) :
    seedAgentIdentity = ("agent_identity".toList.map Char.toNat) ∧
    identityPda asset = seedAgentIdentity ++ asset := by
  constructor
  · decide
  · rfl

theorem executive_pda_seeds (authority : Addr) :
    seedExecutiveProfile = ("executive_profile".toList.map Char.toNat) ∧
    executiveProfilePda authority = seedExecutiveProfile ++ authority := by
  constructor
  · decide
  · rfl

theorem delegate_execute_ok :
    delegateThenExecute = .ok () := by
  decide

end AgentRegistry
