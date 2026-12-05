import Metaplex.Registry
import Metaplex.Winternitz

/-
Kernel checks for Winternitz one-time agent authority.
Parameters are stated in `Metaplex/Winternitz.lean`.
-/

namespace WinternitzAgents

open Metaplex.Registry
open Metaplex.Winternitz

theorem winternitz_fund_and_action :
    fundThenAction = .ok { funds := 16, actions := [9], used := [2, 1] } := by
  decide

theorem winternitz_replay_rejected :
    replayFund = .error .consumed := by
  decide

theorem winternitz_second_message_rejected :
    secondFundMessage = .error .consumed := by
  decide

theorem winternitz_fresh_key_once :
    freshOnce = .ok { funds := 20, actions := [3], used := [3] } ∧
    onceThenAgain = .error .consumed := by
  decide

theorem winternitz_rejects_ed25519_shape :
    ed25519SigShape.length = 64 ∧
    ed25519Rejected = .error .badSig ∧
    (match ed25519Rejected with
      | .ok _ => false
      | .error _ => startAgent.used == []) = true := by
  decide

theorem winternitz_bad_signature_rejected :
    badSigRejected = .error .badSig := by
  decide

theorem winternitz_fund_move_leaves_token_unset :
    (match pTokenRegistered with
      | .ok s => tokenOf s pTokenAsset
      | .error _ => none) = some none ∧
    (match fundThenAction with
      | .ok _ => true
      | .error _ => false) = true := by
  decide

end WinternitzAgents
