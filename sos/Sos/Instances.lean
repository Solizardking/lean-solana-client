import Sos.Memo
import Sos.Respects

/-!
# The kit's CPI building blocks with nothing assumed about the programs called

Each of lean-solana-kit's CPI theorems takes the callee's behaviour as a hypothesis (`TransferCheckedSpec`,
`MintToSpec`, `BurnSpec`, `AllocateZeroSpec`, `AgaveSigners`). With the runtime's handler being our model
`sosHandler pid cs` (System, SPL Token, Token-2022, Memo, and Agave's signer rule), those hypotheses are
theorems (Sos/Specs.lean), so here they are gone: what is left is the layout facts the kit states (accounts
above the stack, balances apart, data within 10 MiB) and `hH : s.cpiHandler = sosHandler pid cs`.

The signer facts become concrete: the caller signed (`∈ cs`), or the seeds derive the address with `pid`.
-/

namespace Sos.Cpi
open LeanSVM LeanSVM.CPI Kit

theorem tokenProgramKey_eq : tokenProgramKey = TOKEN := rfl

theorem transferTokens_ok_sos {pid : ByteArray} {cs : List ByteArray} {tp source mint dest auth : AccountView}
    {amt : UInt64} {dec : UInt8} {s s' : SvmState} {u : Unit} (hH : s.cpiHandler = sosHandler pid cs)
    (hsp : 376 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hauth : AboveStack s.stackSp auth)
    (hap : Kit.Apart (source + 152) (dest + 152))
    (hmax : s.readU64 (source + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (h : transferTokens tp source mint dest auth amt dec s = .ok u s') :
    TokenMoved s s' (s.stackSp - 376) s.stackSp source mint dest auth amt dec :=
  (transferTokens_ok hsp htp hsrc hmint hdst hauth (P := fun _ _ _ => True)
    (hH ▸ sos_transferChecked pid cs (Or.inl rfl)) hap hmax (fun _ _ => trivial) h).1

theorem transferTokensSigned_ok_sos {pid : ByteArray} {cs : List ByteArray} {tp source mint dest pda : AccountView}
    {amt : UInt64} {dec : UInt8} {tag : UInt32} {keySeed : Ptr} {bump : UInt8} {s s' : SvmState} {u : Unit}
    (hH : s.cpiHandler = sosHandler pid cs)
    (hsp : 448 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp keySeed)
    (hap : Kit.Apart (source + 152) (dest + 152))
    (hmax : s.readU64 (source + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (h : transferTokensSigned tp source mint dest pda amt dec tag keySeed bump s = .ok u s') :
    TokenMoved s s' (s.stackSp - 448) s.stackSp source mint dest pda amt dec ∧
    (bytesAt s.mem (pda + 8) 32 ∉ cs →
      createProgramAddress [tagBytes tag, bytesAt s.mem keySeed 32, ⟨#[bump]⟩] pid = some (bytesAt s.mem (pda + 8) 32)) := by
  obtain ⟨hm, hd, -⟩ := transferTokensSigned_ok hsp htp hsrc hmint hdst hpda hks (P := fun _ _ _ => True)
    (hH ▸ sos_transferChecked pid cs (Or.inl rfl)) hap hmax (fun _ _ => trivial) h
  exact ⟨hm, hd (· ∈ cs) pid (hH ▸ sos_agaveSigners pid cs)⟩

theorem tokenMintToSigned_ok_sos {pid : ByteArray} {cs : List ByteArray} {tp mint dest pda : AccountView}
    {amt : UInt64} {tag : UInt32} {keySeed : Ptr} {bump : UInt8} {s s' : SvmState} {u : Unit} {K : Key4}
    (hK : K = TOKEN ∨ K = TOKEN22) (hH : s.cpiHandler = sosHandler pid cs)
    (hsp : 368 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint) (hdst : AboveStack s.stackSp dest)
    (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp keySeed) (hprog : key s (tp + 8) = K)
    (hap : Kit.Apart (mint + 124) (dest + 152))
    (hmax : s.readU64 (mint + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (h : tokenMintToSigned tp mint dest pda amt tag keySeed bump s = .ok u s') :
    MintMoved s s' (s.stackSp - 368) s.stackSp mint dest pda amt ∧
    (bytesAt s.mem (pda + 8) 32 ∉ cs →
      createProgramAddress [tagBytes tag, bytesAt s.mem keySeed 32, ⟨#[bump]⟩] pid = some (bytesAt s.mem (pda + 8) 32)) := by
  obtain ⟨hm, hd, -⟩ := tokenMintToSigned_ok hsp htp hmint hdst hpda hks (hH ▸ sos_mintTo pid cs hK) hprog hap hmax h
  exact ⟨hm, hd (· ∈ cs) pid (hH ▸ sos_agaveSigners pid cs)⟩

theorem tokenBurn_ok_sos {pid : ByteArray} {cs : List ByteArray} {tp acct mint auth : AccountView} {amt : UInt64}
    {s s' : SvmState} {u : Unit} {K : Key4} (hK : K = TOKEN ∨ K = TOKEN22) (hH : s.cpiHandler = sosHandler pid cs)
    (hsp : 272 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hacct : AboveStack s.stackSp acct) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth) (hprog : key s (tp + 8) = K)
    (hap : Kit.Apart (acct + 152) (mint + 124))
    (hmax : s.readU64 (acct + 80) ≤ 10485760 ∧ s.readU64 (mint + 80) ≤ 10485760)
    (h : tokenBurn tp acct mint auth amt s = .ok u s') :
    BurnMoved s s' (s.stackSp - 272) s.stackSp acct mint auth amt :=
  (tokenBurn_ok hsp htp hacct hmint hauth (hH ▸ sos_burn pid cs hK) hprog hap hmax h).1

theorem systemTransfer_ok_sos {pid : ByteArray} {cs : List ByteArray} {sys src dst : AccountView} {amt : UInt64}
    {s s' : SvmState} {u : Unit} (hH : s.cpiHandler = sosHandler pid cs)
    (hsp : 200 ≤ s.stackSp.toNat)
    (hsys : AboveStack s.stackSp sys) (hsrc : AboveStack s.stackSp src) (hdst : AboveStack s.stackSp dst)
    (hkey : key s (sys + 8) = SYSTEM) (hap : Kit.Apart (src + 72) (dst + 72))
    (h : systemTransfer sys src dst amt s = .ok u s') :
    LamportsMoved s s' (s.stackSp - 200) s.stackSp src dst amt :=
  (systemTransfer_ok hsp hsys hsrc hdst (hH ▸ sos_systemTransfer pid cs) hkey hap h).1

theorem systemAllocateSigned_ok_sos {pid : ByteArray} {cs : List ByteArray} {sys pda : AccountView} {tag : UInt32}
    {keySeed : Ptr} {bump : UInt8} {s s' : SvmState} {u : Unit} (hH : s.cpiHandler = sosHandler pid cs)
    (hsp : 200 ≤ s.stackSp.toNat)
    (hsys : AboveStack s.stackSp sys) (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp keySeed)
    (hkey : key s (sys + 8) = (0, 0, 0, 0))
    (h : systemAllocateSigned sys pda 0 tag keySeed bump s = .ok u s') :
    (∀ x : UInt64, x.toNat < (s.stackSp - 200).toNat ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    (bytesAt s.mem (pda + 8) 32 ∉ cs →
      createProgramAddress [tagBytes tag, bytesAt s.mem keySeed 32, ⟨#[bump]⟩] pid = some (bytesAt s.mem (pda + 8) 32)) := by
  obtain ⟨-, -, fr, hd⟩ := systemAllocateSigned_ok hsp hsys hpda hks (hH ▸ sos_allocateZero pid cs) hkey h
  exact ⟨fr, hd (· ∈ cs) pid (hH ▸ sos_agaveSigners pid cs)⟩

end Sos.Cpi
