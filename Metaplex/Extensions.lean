import Metaplex.Core
import Metaplex.Registry
import Metaplex.Winternitz

/-
# Extensions: general W-OTS parameters, and delegations after a Core transfer

Two generalisations listed as open in `aristotle/metaplex_spec.md`.

1. **Winternitz for general parameters.** Width `w` (chain length `w - 1`),
   `n` message digits, and a checksum `Σ (w - 1 - dᵢ)` written as `L` base-`w`
   digits (most significant first). The fixed instance in `Winternitz.lean` is
   `w = 16, n = 3, L = 2`. Hash chains are over an abstract `step : Nat → Nat`,
   so the combinatorial results hold for any hash.

2. **Agent Tools delegations after an MPL Core transfer.** A joint world of a
   Core asset table and the registry. In the current model `Registry.Identity.owner`
   is a snapshot taken at registration. The theorems below make the
   consequences explicit (a stale delegation keeps working, the old owner can
   still delegate, the new owner cannot), and then state two fixes: delegate
   against the live Core owner, and clear delegations in a Transfer hook (the
   AgentIdentity plugin registers a Transfer lifecycle hook on the live program).
   Whether the live Agent Tools program behaves like the snapshot model or like
   the fixes has not been checked against its source.
-/

namespace Metaplex.Extensions

/-! ## 1. Generalised Winternitz -/

namespace WotsG

/-- `iter f k x` applies `f` `k` times. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-- `L` base-`w` digits of `c`, most significant first. -/
def encodeBE (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | L + 1, c => encodeBE w L (c / w) ++ [c % w]

def checksum (w : Nat) (m : List Nat) : Nat :=
  m.foldr (fun d acc => (w - 1 - d) + acc) 0

def allDigits (w L : Nat) (m : List Nat) : List Nat :=
  m ++ encodeBE w L (checksum w m)

def sign (f : Nat → Nat) (secrets digits : List Nat) : List Nat :=
  List.zipWith (fun sk d => iter f d sk) secrets digits

def pub (f : Nat → Nat) (w : Nat) (secrets : List Nat) : List Nat :=
  secrets.map (iter f (w - 1))

def verify (f : Nat → Nat) (w : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | pk :: pks, s :: ss, d :: ds => decide (d < w) && iter f (w - 1 - d) s == pk && verify f w pks ss ds
  | _, _, _ => false

def Valid (w n : Nat) (m : List Nat) : Prop := m.length = n ∧ ∀ d ∈ m, d < w

theorem iter_add (f : Nat → Nat) (a b x : Nat) : iter f (a + b) x = iter f a (iter f b x) := by
  -- closed by lean-prover (automation)
  induction a <;> grind [iter]

theorem encodeBE_length (w L c : Nat) : (encodeBE w L c).length = L := by
  -- closed by lean-prover (DeepSeek-Prover-V2-7B, whole proof)
  induction L generalizing c with
  | zero => simp [encodeBE]
  | succ L ih =>
    cases w with
    | zero => simp_all [encodeBE]
    | succ w =>
      cases c <;> simp_all [encodeBE, List.length_cons, Nat.div_eq_of_lt]
      <;> omega

theorem encodeBE_digits_lt (w L c : Nat) (hw : 0 < w) : ∀ d ∈ encodeBE w L c, d < w := by
  induction L generalizing c with
  | zero => simp [encodeBE]
  | succ k ih =>
    intro d hd
    simp only [encodeBE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hd | rfl
    · exact ih _ d hd
    · exact Nat.mod_lt _ hw

theorem checksum_le (w : Nat) (m : List Nat) : checksum w m ≤ m.length * (w - 1) := by
  induction m with
  | nil => simp [checksum]
  | cons d ds ih =>
    simp only [checksum, List.foldr_cons, List.length_cons] at ih ⊢
    rw [Nat.succ_mul]; omega

/-- Fixed-width big-endian encoding is order-reflecting: a smaller value has a
    strictly smaller digit somewhere. -/
theorem encodeBE_lex (w L c c' : Nat) (hw : 0 < w) (hlt : c' < c) (hc : c < w ^ L) :
    ∃ i, ∃ (h1 : i < (encodeBE w L c').length) (h2 : i < (encodeBE w L c).length),
      (encodeBE w L c')[i] < (encodeBE w L c)[i] := by
  induction L generalizing c c' with
  | zero => simp at hc; omega
  | succ k ih =>
    have hdiv : c' / w ≤ c / w := Nat.div_le_div_right (Nat.le_of_lt hlt)
    by_cases hq : c' / w < c / w
    · have hck : c / w < w ^ k := by
        rw [Nat.div_lt_iff_lt_mul hw]; rw [Nat.pow_succ] at hc; exact hc
      obtain ⟨i, h1, h2, hi⟩ := ih (c / w) (c' / w) hq hck
      refine ⟨i, by simp [encodeBE]; omega, by simp [encodeBE]; omega, ?_⟩
      simp only [encodeBE]
      rw [List.getElem_append_left h1, List.getElem_append_left h2]
      exact hi
    · have heq : c' / w = c / w := by omega
      have hmod : c' % w < c % w := by
        have e1 := Nat.div_add_mod c' w
        have e2 := Nat.div_add_mod c w
        rw [heq] at e1; omega
      refine ⟨k, by simp [encodeBE, encodeBE_length], by simp [encodeBE, encodeBE_length], ?_⟩
      simp only [encodeBE]
      rw [List.getElem_append_right (by simp [encodeBE_length]),
          List.getElem_append_right (by simp [encodeBE_length])]
      simpa [encodeBE_length] using hmod

/-- Digitwise domination never increases the checksum. -/
theorem checksum_le_of_dominates (w : Nat) :
    ∀ (m m' : List Nat), m.length = m'.length → (∀ d ∈ m', d < w) →
      (∀ i (h1 : i < m.length) (h2 : i < m'.length), m[i] ≤ m'[i]) →
      checksum w m' ≤ checksum w m
  | [], [], _, _, _ => Nat.le_refl _
  | d :: ds, d' :: ds', hl, hw, hdom => by
    have hd := hdom 0 (by simp) (by simp)
    have hd'w := hw d' (by simp)
    have ih := checksum_le_of_dominates w ds ds' (by simpa using hl)
      (fun x hx => hw x (by simp [hx]))
      (fun i h1 h2 => hdom (i + 1) (by simp; omega) (by simp; omega))
    simp only [checksum, List.foldr_cons] at ih ⊢
    simp only [List.getElem_cons_zero] at hd
    omega
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- If `m'` dominates `m` digitwise and differs somewhere, its checksum is smaller. -/
theorem checksum_lt_of_dominates (w : Nat) :
    ∀ (m m' : List Nat), m.length = m'.length → (∀ d ∈ m', d < w) →
      (∀ i (h1 : i < m.length) (h2 : i < m'.length), m[i] ≤ m'[i]) → m ≠ m' →
      checksum w m' < checksum w m
  | [], [], _, _, _, hne => absurd rfl hne
  | d :: ds, d' :: ds', hl, hw, hdom, hne => by
    have hd := hdom 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at hd
    have hd'w := hw d' (by simp)
    have hw' : ∀ x ∈ ds', x < w := fun x hx => hw x (by simp [hx])
    have hdom' : ∀ i (h1 : i < ds.length) (h2 : i < ds'.length), ds[i] ≤ ds'[i] :=
      fun i h1 h2 => hdom (i + 1) (by simp; omega) (by simp; omega)
    have hle := checksum_le_of_dominates w ds ds' (by simpa using hl) hw' hdom'
    simp only [checksum, List.foldr_cons] at hle ⊢
    by_cases hdd : d = d'
    · subst hdd
      have hne' : ds ≠ ds' := fun e => hne (by rw [e])
      have := checksum_lt_of_dominates w ds ds' (by simpa using hl) hw' hdom' hne'
      simp only [checksum] at this
      omega
    · omega
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl

/-- **General checksum domination.** For any width `w ≥ 2`, message length `n`
    and checksum width `L` with `n·(w-1) < w^L`, two distinct valid messages
    have a position where the second's digit is strictly smaller. -/
theorem checksum_domination (w n L : Nat) (hw : 2 ≤ w) (hL : n * (w - 1) < w ^ L)
    (m m' : List Nat) (hm : Valid w n m) (hm' : Valid w n m') (hne : m ≠ m') :
    ∃ i, ∃ (h1 : i < (allDigits w L m').length) (h2 : i < (allDigits w L m).length),
      (allDigits w L m')[i] < (allDigits w L m)[i] := by
  obtain ⟨hl, hd⟩ := hm
  obtain ⟨hl', hd'⟩ := hm'
  have hw0 : 0 < w := by omega
  by_cases hex : ∃ j, ∃ (h1 : j < m'.length) (h2 : j < m.length), m'[j] < m[j]
  · obtain ⟨j, h1, h2, hj⟩ := hex
    refine ⟨j, by simp [allDigits]; omega, by simp [allDigits]; omega, ?_⟩
    simp only [allDigits]
    rw [List.getElem_append_left h1, List.getElem_append_left h2]
    exact hj
  · have hdom : ∀ i (h1 : i < m.length) (h2 : i < m'.length), m[i] ≤ m'[i] := by
      intro i h1 h2
      exact Nat.le_of_not_lt (fun h => hex ⟨i, h2, h1, h⟩)
    have hlt := checksum_lt_of_dominates w m m' (by omega) hd' hdom hne
    have hcb : checksum w m < w ^ L := by
      have := checksum_le w m; rw [hl] at this; omega
    obtain ⟨i, h1, h2, hi⟩ := encodeBE_lex w L _ _ hw0 hlt hcb
    refine ⟨n + i, by simp [allDigits, encodeBE_length] at h1 ⊢; omega,
      by simp [allDigits, encodeBE_length] at h2 ⊢; omega, ?_⟩
    simp only [allDigits]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simpa [hl, hl'] using hi

/-- **General correctness.** For any hash step, width, and digit list of
    nibbles below `w`, the honest signature verifies. -/
theorem verify_sign (f : Nat → Nat) (w : Nat) :
    ∀ (secrets digits : List Nat), secrets.length = digits.length → (∀ d ∈ digits, d < w) →
      verify f w (pub f w secrets) (sign f secrets digits) digits = true := by
  intro secrets
  induction secrets with
  | nil => intro digits hlen _; cases digits <;> simp_all [verify, pub, sign]
  | cons sk sks ih =>
    intro digits hlen hd
    cases digits with
    | nil => simp at hlen
    | cons d ds =>
      have hdw : d < w := hd d (by simp)
      have := ih ds (by simpa using hlen) (fun x hx => hd x (by simp [hx]))
      simp only [pub, sign, List.map_cons, List.zipWith_cons_cons, verify] at this ⊢
      have hc : iter f (w - 1 - d) (iter f d sk) = iter f (w - 1) sk := by
        rw [← iter_add]; congr 1; omega
      simp [hdw, hc, this]

/-- The fixed instance agrees with `Winternitz.lean`: `w = 16`, `L = 2`. -/
theorem instance_matches (a b c : Nat) :
    allDigits 16 2 [a, b, c] = Metaplex.Winternitz.allDigits [a, b, c] := by
  simp [allDigits, encodeBE, checksum, Metaplex.Winternitz.allDigits,
    Metaplex.Winternitz.checksum, Metaplex.Winternitz.chainEnd]
  omega

/-- Sanity: the parameters of the fixed instance satisfy the side condition. -/
example : 3 * (16 - 1) < 16 ^ 2 := by decide

/-- Non-vacuity: two distinct valid messages and the dominating position. -/
example : allDigits 16 2 [0, 4, 7] = [0, 4, 7, 2, 2] ∧ allDigits 16 2 [0, 5, 7] = [0, 5, 7, 2, 1] := by
  decide

end WotsG

/-! ## 2. Delegations after a Core transfer -/

namespace Transfer

open Metaplex.Core (CoreAsset CoreCollection)
open Metaplex.Registry (RegState RErr Identity)

structure World where
  reg : RegState
  /-- The live Core asset (one per agent in this slice). -/
  asset : CoreAsset

/-- A Core transfer. The registry is not told about it. -/
def coreTransfer (w : World) (col : Option CoreCollection) (signer program newOwner : List Nat) :
    Except Metaplex.Core.CoreErr World :=
  match Metaplex.Core.transferAsset w.asset col signer program newOwner with
  | .ok a => .ok { w with asset := a }
  | .error e => .error e

/-- Fix A: delegate only with the *live* Core owner's signature. -/
def delegateLive (w : World) (authority signer : List Nat) : Except RErr World :=
  if signer != w.asset.owner then .error .notOwner
  else match Metaplex.Registry.delegateExec w.reg w.asset.address authority
      ((Metaplex.Registry.findIdentity w.reg w.asset.address).elim signer (·.owner)) with
    | .ok r => .ok { w with reg := r }
    | .error e => .error e

/-- Fix B: a Transfer hook that drops every delegation for the asset. -/
def transferWithHook (w : World) (col : Option CoreCollection) (signer program newOwner : List Nat) :
    Except Metaplex.Core.CoreErr World :=
  match coreTransfer w col signer program newOwner with
  | .ok w' => .ok { w' with reg := { w'.reg with
      delegations := w'.reg.delegations.filter (fun d => d.asset != w.asset.address) } }
  | .error e => .error e

/-- A Core transfer leaves the registry untouched. -/
theorem coreTransfer_reg {w w' : World} {col signer program newOwner}
    (h : coreTransfer w col signer program newOwner = .ok w') : w'.reg = w.reg := by
  -- closed by lean-prover (automation)
  grind [coreTransfer]

/-- **Finding (snapshot model).** A delegation made before a transfer still
    authorises execution afterwards. -/
theorem stale_delegation_survives {w w' : World} {col signer program newOwner exec}
    (hx : Metaplex.Registry.executeAs w.reg w.asset.address exec = .ok ())
    (h : coreTransfer w col signer program newOwner = .ok w') :
    Metaplex.Registry.executeAs w'.reg w'.asset.address exec = .ok () := by
  have hreg := coreTransfer_reg h
  unfold coreTransfer at h
  split at h
  · rename_i a ha
    cases h
    have := Metaplex.Core.transferAsset_effect ha
    subst this
    simpa [hreg] using hx
  · simp at h

/-- **Finding (snapshot model).** After a transfer, the registry still names
    the old owner, so the new owner's `delegateExec` is refused whenever the
    two differ. -/
theorem new_owner_cannot_delegate {w w' : World} {col signer program newOwner exec}
    (i : Identity) (hi : Metaplex.Registry.findIdentity w.reg w.asset.address = some i)
    (hne : newOwner ≠ i.owner)
    (h : coreTransfer w col signer program newOwner = .ok w') :
    Metaplex.Registry.delegateExec w'.reg w'.asset.address exec newOwner = .error .notOwner := by
  unfold coreTransfer at h
  split at h
  · rename_i a ha
    cases h
    have := Metaplex.Core.transferAsset_effect ha
    subst this
    simp [Metaplex.Registry.delegateExec, hi, Ne.symm hne]
  · simp at h

/-- Fix A works: `delegateLive` only succeeds with the live owner's signature. -/
theorem delegateLive_requires_live_owner {w w' : World} {authority signer}
    (h : delegateLive w authority signer = .ok w') : signer = w.asset.owner := by
  -- closed by lean-prover (automation)
  grind [delegateLive]

/-- Fix B works: after a hooked transfer nobody can execute for the asset. -/
theorem hook_clears_execution {w w' : World} {col signer program newOwner exec}
    (h : transferWithHook w col signer program newOwner = .ok w') :
    Metaplex.Registry.executeAs w'.reg w.asset.address exec = .error .notDelegated := by
  unfold transferWithHook at h
  split at h
  · cases h
    simp [Metaplex.Registry.executeAs]
    intro x _ h1 h2
    exact absurd h2 h1
  · simp at h

/-! ### Non-vacuity: the findings actually happen -/

open Metaplex.Core in
/-- A registered agent whose owner delegated to `exec`. -/
def demoWorld : World :=
  { reg := { identities := [{ asset := sampleAssetAddr, owner := sampleOwner, token := none }]
             executives := [{ authority := Metaplex.Registry.demoExec }]
             delegations := [{ asset := sampleAssetAddr, authority := Metaplex.Registry.demoExec }] }
    asset := assetWithRoyalties }

def buyer : List Nat := List.replicate 32 0xBB

def afterSale : Except Metaplex.Core.CoreErr World :=
  coreTransfer demoWorld (some Metaplex.Core.sampleCollection) Metaplex.Core.sampleOwner
    Metaplex.Core.allowProgram buyer

/-- The sale goes through, the old delegate can still execute, and the buyer
    cannot delegate. -/
example : (match afterSale with
    | .ok w => (Metaplex.Registry.executeAs w.reg w.asset.address Metaplex.Registry.demoExec).toBool &&
        !(Metaplex.Registry.delegateExec w.reg w.asset.address Metaplex.Registry.demoExec buyer).toBool &&
        w.asset.owner == buyer
    | .error _ => false) = true := by decide

/-- With the Transfer hook, the old delegate is cut off. -/
example : (match transferWithHook demoWorld (some Metaplex.Core.sampleCollection)
      Metaplex.Core.sampleOwner Metaplex.Core.allowProgram buyer with
    | .ok w => !(Metaplex.Registry.executeAs w.reg w.asset.address Metaplex.Registry.demoExec).toBool
    | .error _ => false) = true := by decide

end Transfer

end Metaplex.Extensions
