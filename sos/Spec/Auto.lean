import Spec.MulDiv
import Spec.Tactics
import Spec.AutoMem
import Kit.Checks

/-!
# Refinement proofs written by a tactic

`refine_auto b ns [loops]` proves `Refines Built.b src` with no proof written by hand: it steps the build
symbolically from its entry (`halts_iff`, the per-instruction lemmas of `Spec.Built.b`), splits at each branch,
crosses each of lean-svm's account walks it is given (`SkipLoopAt` facts, found in the build by
scripts/proof-gen.mjs) with `skip_loop_set`, and at each exit evaluates the Lean source on the same memory
(every definition of the program's namespace `ns`, lean-svm's library by the KERNEL RECIPE: `bind_apply`,
`andThen_ok`, …) and compares. See Spec/AUTO.md for the programs it covers.
-/

set_option linter.unusedSimpArgs false

namespace Spec
open LeanSVM Lean Meta Elab Tactic

theorem halts_congr_reg {is : Array Insn} {r r' : Nat → UInt64} {pc : Nat} {f : List Frame} {e : SvmState} {o : Out}
    (hr : ∀ i, r i = r' i) (h : Halts is ⟨r, pc, f, e⟩ o) : Halts is ⟨r', pc, f, e⟩ o := by
  rw [← funext hr]; exact h

/-- lean-svm's account walk as one step: the loop at `pc` leaves to `exit` with N zero, the cursor C where
`skipAccounts` ends and the scratch T anything. -/
theorem skip_loop_set {is : Array Insn} {pc exit N T C : Nat} (hl : SkipLoopAt is pc exit N T C)
    (hNT : N ≠ T) (hNC : N ≠ C) (hTC : T ≠ C) {o : Out} :
    ∀ (reg : Nat → UInt64) (frames : List Frame) (env : SvmState), Halts is ⟨reg, pc, frames, env⟩ o →
    ∃ t s, skipV env (reg C) (reg N).toNat = s ∧ Halts is ⟨set (set (set reg N 0) T t) C s, exit, frames, env⟩ o := by
  suffices h : ∀ reg frames env, Halts is ⟨reg, pc, frames, env⟩ o →
      ∃ t, Halts is ⟨set (set (set reg N 0) T t) C (skipV env (reg C) (reg N).toNat), exit, frames, env⟩ o from
    fun reg frames env hh => let ⟨t, h'⟩ := h reg frames env hh; ⟨t, _, rfl, h'⟩
  suffices ∀ n reg frames env, (reg N).toNat = n → Halts is ⟨reg, pc, frames, env⟩ o →
      ∃ t, Halts is ⟨set (set (set reg N 0) T t) C (skipV env (reg C) n), exit, frames, env⟩ o from
    fun reg frames env => this _ reg frames env rfl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hl
  have hTN := hNT.symm; have hCN := hNC.symm; have hCT := hTC.symm
  intro n
  induction n with
  | zero =>
    intro reg frames env hr h
    have hz : reg N = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    rw [halts_iff] at h
    simp [step, h0, Src.get, jumpTaken, hz] at h
    refine ⟨reg T, halts_congr_reg (fun i => ?_) h⟩
    by_cases a : i = C <;> by_cases b : i = T <;> by_cases c : i = N <;> simp_all [set, skipV]
  | succ n ih =>
    intro reg frames env hr h
    have hz : reg N ≠ 0 := by intro e; rw [e] at hr; simp at hr
    have hdup := u8_toUInt64_eq (env.readU8 (reg C)) 255 (by decide)
    have hn : (reg N + 18446744073709551615).toNat = n := by
      rw [UInt64.toNat_add]; have := (reg N).toNat_lt; simp; omega
    by_cases hd : env.readU8 (reg C) = 0xFF
    · have hd' : (env.readU8 (reg C)).toUInt64 = 255 := hdup.mpr hd
      iterate 10 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', h0, h1, h2, h3,
        h4, h5, h6, h7, h8, h9, h10, h11, h12, hNT, hNC, hTC, hTN, hCN, hCT, Nat.add_assoc] at h)
      obtain ⟨t, hh⟩ := ih _ frames env (by simpa [set, hNT, hNC] using hn) h
      refine ⟨t, halts_congr_reg (fun i => ?_) hh⟩
      by_cases a : i = C <;> by_cases b : i = T <;> by_cases c : i = N <;> simp_all [set, skipV, nextAcc]
    · have hd' : (env.readU8 (reg C)).toUInt64 ≠ 255 := fun e => hd (hdup.mp e)
      iterate 9 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', h0, h1, h2, h3,
        h4, h5, h6, h7, h8, h9, h10, h11, h12, hNT, hNC, hTC, hTN, hCN, hCT, Nat.add_assoc] at h)
      obtain ⟨t, hh⟩ := ih _ frames env (by simpa [set, hNT, hNC] using hn) h
      refine ⟨t, halts_congr_reg (fun i => ?_) hh⟩
      by_cases a : i = C <;> by_cases b : i = T <;> by_cases c : i = N <;> simp_all [set, skipV, nextAcc]

/-- `x - k` as the build computes it, `x + (2^64 - k)`. -/
theorem sub_lit (x : UInt64) (k : Nat) :
    x - (no_index (OfNat.ofNat k : UInt64)) = x + UInt64.ofNat (2 ^ 64 - k % 2 ^ 64) := by
  apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add]
  simp only [UInt64.toNat_sub, UInt64.toNat_ofNat, UInt64.toNat_ofNat']; omega

theorem add_left_comm' (a b c : UInt64) : a + (b + c) = b + (a + c) := by
  rw [← UInt64.add_assoc, UInt64.add_comm a b, UInt64.add_assoc]

/-- A program's code not yet reached stays as it is (with `andThen_congr`, the source runs lazily). -/
@[congr] theorem bind_congr_lazy {α β : Type} {x x' : SolanaM α} (f : α → SolanaM β) (h : x = x') :
    x >>= f = x' >>= f := h ▸ rfl
@[congr] theorem bind_congr_lazy' {α β : Type} {x x' : SolanaM α} (f : α → SolanaM β) {s s' : SvmState} (h : x = x')
    (hs : s = s') : (x >>= f) s = (x' >>= f) s' := h ▸ hs ▸ rfl

/-- Every definition of the namespace `ns` (the program's own, private ones included), as identifiers. -/
def nsDefs (ns : Name) : MetaM (Array Ident) := do
  let env ← getEnv
  let mut out := #[]
  let some mod := env.getModuleIdxFor? (ns ++ `entrypoint) | throwError "no {ns}.entrypoint"
  for n in env.header.moduleData[mod.toNat]!.constNames do
    let n' := (privateToUserName? n).getD n
    unless ns.isPrefixOf n' && !n'.isInternalDetail do continue
    if let some (.defnInfo d) := env.find? n then
      unless (← isProp d.type) do out := out.push (mkIdent n)
  return out

/-- A tactic, failing on its first error (never logging it and going on with `sorry`). -/
def runT (t : TacticM Syntax) : TacticM Unit := do Term.withoutErrToSorry (evalTactic (← t))

/-- The first `if` of the goal, in the order the source runs (a condition with no bound variables). -/
def headIte : TacticM (Option Expr) := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  return (t.find? fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars).map (·.getArg! 1)

theorem not_le_of_lt' {a b : UInt64} (h : a < b) : ¬ b ≤ a := UInt64.not_le.mpr h
theorem not_lt_of_le' {a b : UInt64} (h : a ≤ b) : ¬ b < a := UInt64.not_lt.mpr h
theorem le_of_not_lt' {a b : UInt64} (h : ¬ a < b) : b ≤ a := UInt64.not_lt.mp h
theorem lt_of_not_le' {a b : UInt64} (h : ¬ a ≤ b) : b < a := UInt64.not_le.mp h

theorem pure_eq {α : Type} (a : α) : (Pure.pure a : SolanaM α) = SolanaM.pure a := id rfl

/-- lean-svm's library as the source runs it: definitions unfolded, and theorems. -/
def libDefs : Array Name := #[``SolanaM.runEntry, ``SolanaM.pure, ``SolanaM.require, ``SolanaM.fail,
  ``rawLoadU8, ``rawLoadU16, ``rawLoadU32, ``rawLoadU64, ``rawStoreU8, ``rawStoreU16, ``rawStoreU32, ``rawStoreU64,
  ``loadU8, ``loadU16, ``loadU32, ``loadU64, ``storeU8, ``storeU16, ``storeU32, ``storeU64, ``stackAlloc,
  ``rawStackAlloc, ``checkedAdd64, ``checkedSub64, ``pubkeyEq, ``LeanSVM.log, ``sysLog, ``sha256, ``sysSha256,
  ``getClock, ``sysGetClock, ``memset, ``sysMemset, ``sysMemset.loop, ``memcpy, ``sysMemcpy, ``sysMemcpy.loop,
  ``sysMemcmp, ``inputStart, ``nextAcc, ``Input.parse1, ``Input.parse2, ``Input.parse3, ``Input.parse4,
  ``Input.parseIxOnly, ``Input.numAccounts, ``Input.firstAccount, ``AccountView.isWritable, ``AccountView.isSigner,
  ``AccountView.ownerPtr, ``AccountView.keyPtr, ``AccountView.dataPtr, ``AccountView.dataLen, ``AccountView.lamports,
  ``AccountView.setLamports, ``AccountView.readDataU8, ``AccountView.readDataU64, ``AccountView.writeDataU8,
  ``AccountView.writeDataU64, ``ABI.accIsWritableOffset, ``ABI.accIsSignerOffset, ``ABI.accOwnerOffset,
  ``ABI.accKeyOffset, ``ABI.accDataLenOffset, ``ABI.accDataOffset, ``ABI.accLamportsOffset, ``Err.notEnoughAccountKeys, ``store, ``Kit.MD.mulDiv64,
  ``Input.parseStrict1, ``Input.parseStrict2, ``AccountView.requireNonDup, ``ABI.nonDupMarker, ``Kit.requireSigner,
  ``Kit.requireWritable, ``Kit.requireKey, ``Kit.requireOwner, ``Kit.requireDistinct]

def libThms : Array Name := #[``pure_eq, ``Kit.MD.slow_eq, `Spec.slow_sp, ``solanaBind_apply, ``andThen_ok, ``andThen_err, ``UInt64.not_lt, ``UInt64.not_le,
  ``UInt64.add_assoc, ``UInt64.add_comm, ``add_left_comm', ``fold_lits, ``sub_lit, ``UInt64.toNat_add,
  ``nextCursor_eq, ``skipAccounts_eq']

/-- `n`'s unfolding as a rewrite with a proof. As a definitional step simp would also make it inside code the run
has not reached (in the continuation of a bind, which `andThen_congr` keeps it from rewriting), and unfold every
path of the program at every exit. -/
def addUnfold (thms : SimpTheorems) (n : Name) : MetaM SimpTheorems := do
  let some e ← getUnfoldEqnFor? n (nonRec := true) | return thms
  let ci ← getConstInfo e
  let pf := mkApp2 (mkConst ``id [.zero]) ci.type (mkConst e (ci.levelParams.map mkLevelParam))
  thms.add (.other n) ci.levelParams.toArray pf

/-- The source run along the goal's path, with the build's facts (the hypotheses). -/
def evalSrc (ns : Name) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut thms ← getSimpTheorems
  thms ← thms.addConst ``bind_apply (post := false)
  for n in libThms do thms ← thms.addConst n
  for n in libDefs ++ (← nsDefs ns).map (·.getId) do thms ← addUnfold thms n
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      thms ← thms.add (.fvar d.fvarId) #[] d.toExpr
      -- `a < b` also settles `b ≤ a`, and `a ≤ b` settles `b < a`: the source may test the other way round
      let ty ← instantiateMVars d.type
      for (r, l) in [(``LT.lt, ``not_le_of_lt'), (``LE.le, ``not_lt_of_le')] do
        if ty.isAppOfArity r 4 && (ty.getArg! 0).isConstOf ``UInt64 then
          thms ← thms.add (.other (d.userName ++ `cmp)) #[] (← mkAppM l #[d.toExpr])
      for (r, l) in [(``LT.lt, ``le_of_not_lt'), (``LE.le, ``lt_of_not_le')] do
        if ty.isAppOfArity ``Not 1 && (ty.getArg! 0).isAppOfArity r 4 && ((ty.getArg! 0).getArg! 0).isConstOf ``UInt64 then
          thms ← thms.add (.other (d.userName ++ `cmp)) #[] (← mkAppM l #[d.toExpr])
  let ctx ← Simp.mkContext (config := { implicitDefEqProofs := false }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simpGoal g ctx (simprocs := #[← Simp.getSimprocs])
  return r.map (·.2)

/-- A generalized register that turned out a numeral on this path (`hj : 1 = c`): `c` replaced by it. -/
partial def substLits (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if let some (_, l, r) := d.type.eq? then
      if r.isFVar && l.isAppOfArity ``OfNat.ofNat 3 then
        if let some g' ← (try some <$> subst g d.fvarId catch _ => pure none) then return ← substLits g'
  return g

set_option hygiene false in
/-- At an exit: the source run on the same memory, evaluated in order along the path the build took; where the
build's facts do not settle a test of the source (it compares in another order), both ways are taken. -/
def srcLeaf (ns : Ident) (evalOnly : Bool) : TacticM Unit := do
  -- the cursors kept as variables while stepping, put back: the source computes them the same way
  runT `(tactic| try subst_vars)
  -- sums in one order on both sides (the build's facts first, then the source evaluated with them)
  runT `(tactic| try simp (config := { decide := true }) only [UInt64.add_assoc, UInt64.add_comm, add_left_comm',
    fold_lits, sub_lit, UInt64.toNat_add, ite_eq_left_iff, ite_eq_right_iff, imp_false, nextAcc, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, UInt64.reduceOfNat, UInt64.reduceAdd,
    UInt64.reduceToNat] at *)
  if (← getUnsolvedGoals).isEmpty then return
  let rec go : Nat → MVarId → TacticM (List MVarId)
    | 0, g => return [g]
    | fuel + 1, g => do
      let some g ← (try evalSrc ns.getId g catch _ => pure (some g)) | return []
      setGoals [g]
      let some c ← headIte | return [g]
      let (g1, g2) ← g.byCases c `hc
      return (← go fuel g1.mvarId) ++ (← go fuel g2.mvarId)
  let gs ← go 64 (← getMainGoal)
  if evalOnly then setGoals gs; return
  let mut left := #[]
  for g in gs do
    setGoals [← substLits g]
    runT `(tactic| try subst_vars)
    -- what is left: the two memories; first with the build's facts as rewrites (cheap), then with all of them
    -- simplified together
    runT `(tactic| try (simp (config := { implicitDefEqProofs := false }) [*, andThen_ok, andThen_err, rawStoreU64,
      rawLoadU64, SolanaM.pure, SolanaM.fail, UInt64.add_assoc, UInt64.add_comm, add_left_comm', fold_lits,
      writeU8_mem, writeU16_mem, writeU32_mem, writeU64_mem, writeBytes_mem]; done))
    runT `(tactic| try simp_all (config := { implicitDefEqProofs := false }) [andThen_ok, andThen_err, rawStoreU64, rawLoadU64, SolanaM.pure, SolanaM.fail, UInt64.not_lt, UInt64.not_le,
      UInt64.add_assoc, UInt64.add_comm, add_left_comm', fold_lits, sub_lit, UInt64.toNat_add, nextAcc, writeU8_mem, writeU16_mem, writeU32_mem, writeU64_mem, writeBytes_mem,
      readU64_mem, readSliceVec_mem, readBytes_mem, r64_w64_same, r64_w64_disjoint])
    -- scratch at different places on the two sides: the input region, write by write
    runT `(tactic| all_goals try ((try refine ⟨?_, ?_⟩) <;> first | (simp_all; done) | (agree_tac <;>
      simp_all [UInt64.add_assoc, UInt64.add_comm, add_left_comm'])))
    -- a path the two sides cannot both take: comparisons that contradict, as sums of naturals
    runT `(tactic| all_goals try (simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add,
      UInt64.toNat_ofNat, ← UInt64.toNat_inj] at *; omega))
    left := left ++ (← getUnsolvedGoals)
  setGoals left.toList

elab "src_leaf " ns:ident : tactic => srcLeaf ns false
/-- The source evaluated only (for looking at what a leaf leaves). -/
elab "src_eval " ns:ident : tactic => srcLeaf ns true

/-- A register file as its eleven values (and, past r10, which no instruction names, whatever it was): a run
keeps one value per register, never a chain of updates. -/
def R (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64) (b : Nat → UInt64) : Nat → UInt64
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | 5 => v5
  | 6 => v6
  | 7 => v7
  | 8 => v8
  | 9 => v9
  | 10 => v10
  | i => b i

@[simp] theorem R_0 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 0 = v0 := id rfl
@[simp] theorem R_1 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 1 = v1 := id rfl
@[simp] theorem R_2 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 2 = v2 := id rfl
@[simp] theorem R_3 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 3 = v3 := id rfl
@[simp] theorem R_4 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 4 = v4 := id rfl
@[simp] theorem R_5 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 5 = v5 := id rfl
@[simp] theorem R_6 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 6 = v6 := id rfl
@[simp] theorem R_7 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 7 = v7 := id rfl
@[simp] theorem R_8 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 8 = v8 := id rfl
@[simp] theorem R_9 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 9 = v9 := id rfl
@[simp] theorem R_10 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 10 = v10 := id rfl

@[simp] theorem set_R_0 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 0 x = R x v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_1 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 1 x = R v0 x v2 v3 v4 v5 v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_2 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 2 x = R v0 v1 x v3 v4 v5 v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_3 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 3 x = R v0 v1 v2 x v4 v5 v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_4 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 4 x = R v0 v1 v2 v3 x v5 v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_5 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 5 x = R v0 v1 v2 v3 v4 x v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_6 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 6 x = R v0 v1 v2 v3 v4 v5 x v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_7 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 7 x = R v0 v1 v2 v3 v4 v5 v6 x v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_8 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 8 x = R v0 v1 v2 v3 v4 v5 v6 v7 x v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_9 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 9 x = R v0 v1 v2 v3 v4 v5 v6 v7 v8 x v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_10 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 10 x = R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

/-- The registers after a branch whose paths met again. -/
def Rite (c : Prop) [Decidable c] (r1 r2 : Nat → UInt64) : Nat → UInt64 := fun i => if c then r1 i else r2 i
@[simp] theorem Rite_R {c : Prop} [Decidable c] {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : UInt64} {b : Nat → UInt64} :
    Rite c (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) (R w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 b) = R (if c then v0 else w0) (if c then v1 else w1) (if c then v2 else w2) (if c then v3 else w3) (if c then v4 else w4) (if c then v5 else w5) (if c then v6 else w6) (if c then v7 else w7) (if c then v8 else w8) (if c then v9 else w9) (if c then v10 else w10) b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => simp [Rite, R]

theorem start_R (a b : UInt64) : set (set (fun _ => 0) 1 a) 10 b = R 0 a 0 0 0 0 0 0 0 0 b (fun _ => 0) := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

theorem R_self (r : Nat → UInt64) : R (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10) r = r := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

/-- Two paths from a branch that meet again at `J` (lean-svm's `nextCursor`, a `min`, …) as one run: the registers,
frames and memory at `J` are the one path's or the other's as the branch went. A run is then stepped once past
the branch, not once per path. -/
theorem halts_join {is : Array Insn} {c : Prop} {_ : Decidable c} {reg : Nat → UInt64} {fr : List Frame} {env : SvmState}
    {o : Out} {a b J : Nat} {r1 r2 : Nat → UInt64} {f1 f2 : List Frame} {e1 e2 : SvmState}
    (h : Halts is ⟨reg, if c then a else b, fr, env⟩ o)
    (h1 : c → Halts is ⟨reg, a, fr, env⟩ o → Halts is ⟨r1, J, f1, e1⟩ o)
    (h2 : ¬c → Halts is ⟨reg, b, fr, env⟩ o → Halts is ⟨r2, J, f2, e2⟩ o) :
    Halts is ⟨Rite c r1 r2, J, if c then f1 else f2, if c then e1 else e2⟩ o := by
  by_cases hc : c
  · have e : Rite c r1 r2 = r1 := funext fun i => by simp [Rite, hc]
    simp only [e, hc, ite_true] at h ⊢; exact h1 hc h
  · have e : Rite c r1 r2 = r2 := funext fun i => by simp [Rite, hc]
    simp only [e, hc, ite_false] at h ⊢; exact h2 hc h

/-- A call that returned, with the callee's scratch registers r1..r5 (and those past r10) unknown. -/
theorem returns_R {is : Array Insn} {f : Frame} {fs : List Frame} {v : UInt64} {env : SvmState} {o : Out}
    (h : Returns is f fs v env o) : ∃ (t1 t2 t3 t4 t5 : UInt64) (b : Nat → UInt64),
      Halts is ⟨R v t1 t2 t3 t4 t5 f.r6 f.r7 f.r8 f.r9 f.r10 b, f.ret, fs, env⟩ o := by
  obtain ⟨r, e0, e6, e7, e8, e9, e10, h⟩ := h
  exact ⟨r 1, r 2, r 3, r 4, r 5, r, by rw [← e0, ← e6, ← e7, ← e8, ← e9, ← e10, R_self]; exact h⟩

/-- The source's mulDiv128Slow, run where its stack pointer has moved: the same run. -/
theorem slow_sp (a b d p x : UInt64) (s : SvmState) :
    Kit.MD.mulDiv128Slow a b d p { s with stackSp := x } =
      match Kit.MD.mulDiv128Slow a b d p s with
      | .ok u s' => .ok u { s' with stackSp := x }
      | .err e s' => .err e { s' with stackSp := x } := by
  unfold Kit.MD.mulDiv128Slow
  simp only [rawStoreU64, bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail]
  split
  · rfl
  · split <;> rfl

/-- mulDiv128Slow fails only with the overflow error. -/
theorem slow_err {a b d p e : UInt64} {s s' : SvmState} (h : Kit.MD.mulDiv128Slow a b d p s = .err e s') :
    e = Err.arithmeticOverflow := by
  unfold Kit.MD.mulDiv128Slow at h
  simp only [rawStoreU64, bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail] at h
  split at h
  · cases h
  · split at h <;> cases h; rfl

/-- A branch, split: only at the instruction to go to (`split at h` would split any `if` in the registers). -/
theorem halts_pc_ite {is : Array Insn} {c : Prop} {_ : Decidable c} {r : Nat → UInt64} {a b : Nat} {f : List Frame}
    {e : SvmState} {o : Out} (h : Halts is ⟨r, if c then a else b, f, e⟩ o) :
    (c ∧ Halts is ⟨r, a, f, e⟩ o) ∨ (¬c ∧ Halts is ⟨r, b, f, e⟩ o) := by
  by_cases hc : c
  · exact .inl ⟨hc, by simpa [hc] using h⟩
  · exact .inr ⟨hc, by simpa [hc] using h⟩

set_option hygiene false in
/-- The branch at `h`, split. -/
def splitTac : TacticM Unit := do
  runT `(tactic| (have h' := halts_pc_ite h; clear h; rcases h' with ⟨hc, h⟩ | ⟨hc, h⟩))
  let mut acc := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    runT `(tactic| try simp only [hc, ite_true, ite_false, not_false_eq_true] at h)
    acc := acc ++ (← getUnsolvedGoals)
  setGoals acc.toList

set_option hygiene false in
/-- One instruction of the build, at `h`. -/
def stepTac : TacticM Unit := do
  runT `(tactic| (rw [halts_iff] at h; simp [step, load, store,
    Src.get, alu64, mov32_ones, jumpTaken, syscall, sysSha256, sysGetClock] at h))
  -- a path that would fault (a division by zero): what avoids it
  let ty ← withMainContext do
    let some d := (← getLCtx).findFromUserName? `h | return none
    pure (some (← instantiateMVars d.type))
  if let some ty := ty then
    if ty.isAppOf ``And then runT `(tactic| obtain ⟨hc, h⟩ := h)
    else if !(ty.isAppOf ``Halts || ty.isAppOf ``Eq || ty.isAppOf ``False) then
      if let some c := ty.find? (fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars) then
        let (g1, g2) ← (← getMainGoal).byCases (c.getArg! 1) `hc
        let mut gs := []
        for g in [g1.mvarId, g2.mvarId] do
          setGoals [g]
          runT `(tactic| try simp [hc] at h)
          gs := gs ++ (← getUnsolvedGoals)
        setGoals gs

/-- `h : Halts is ⟨_, pc, _, _⟩ o`: its `pc` (a numeral, or `none` while a branch is not yet split). -/
def haltsPc : TacticM (Option (Option Nat)) := withMainContext do
  let some d := (← getLCtx).findFromUserName? `h | return none
  let ty ← instantiateMVars d.type
  unless ty.isAppOfArity ``Halts 3 do return none
  let m := ty.getArg! 1
  unless m.isAppOfArity ``Mach.mk 4 do return none
  return some (m.getArg! 1).nat?

/-- `if s.readU8 c = 255 then … else …`: lean-svm's `nextCursor` (is the account a duplicate?). -/
def isCursor (e : Expr) : Bool :=
  e.isAppOfArity ``ite 5 && (e.getArg! 1).isAppOfArity ``Eq 3 &&
    ((e.getArg! 1).getArg! 1).isAppOfArity ``SvmState.readU8 2 &&
    ((e.getArg! 1).getArg! 2).isAppOfArity ``OfNat.ofNat 3

/-- In `h`, each register that a joined branch left as lean-svm's `nextCursor` (`if s.readU8 c = 255 then …`) becomes a variable `c` with `hj : (if …) = c`, so that terms stay small. -/
def genIte : TacticM Unit := withMainContext do
  let some d := (← getLCtx).findFromUserName? `h | return
  let ty ← instantiateMVars d.type
  unless ty.isAppOfArity ``Halts 3 do return
  let m := ty.getArg! 1
  unless m.isAppOfArity ``Mach.mk 4 do return
  let r := m.getArg! 0
  unless r.isAppOfArity ``R 12 do return
  let vs := r.getAppArgs.filter isCursor
  if vs.isEmpty then return
  let args := vs.toList.eraseDups.toArray.map fun v => { expr := v, xName? := `c, hName? := `hj : GeneralizeArg }
  let (_, _, g) ← (← getMainGoal).generalizeHyp args #[d.fvarId]
  replaceMainGoal [g]

set_option hygiene false in
/-- Step every goal's run until it exits (or reaches `stop`): account walks by their `SkipLoopAt` facts,
branches that meet again (`joins`: branch ↦ meeting point) by `halts_join`, other branches split. -/
partial def symGoals (loops : Array (Nat × Term)) (calls : Array (Nat × Term × Term)) (joins : Array (Nat × Nat)) (stop : Option Nat) : TacticM Unit := do
  let mut acc := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    symOne
    acc := acc ++ (← getUnsolvedGoals)
  setGoals acc.toList
where
  symOne : TacticM Unit := do
    match ← haltsPc with
    | none => return
    | some none => splitTac; symGoals loops calls joins stop
    | some (some pc) =>
      if stop == some pc then return
      if let some (_, sl, dl) := calls.find? (·.1 == pc) then
        -- a call into lean-svm's mulDiv128Slow: what Kit's copy of its source returns
        runT `(tactic| have h' := slow_call $sl $dl (by simp) h)
        runT `(tactic| clear h)
        withMainContext do
          let some d := (← getLCtx).findFromUserName? `h' | throwError "slow_call"
          let x := (← instantiateMVars d.type).getAppArgs.back!
          let (_, _, g) ← (← getMainGoal).generalizeHyp #[{ expr := x, xName? := `res, hName? := `hm }] #[d.fvarId]
          replaceMainGoal [g]
        runT `(tactic| cases res <;> simp only [Returns.of] at h' <;> obtain ⟨_, _, _, _, _, _, h⟩ := returns_R h')
        runT `(tactic| all_goals try obtain rfl := slow_err hm)
        runT `(tactic| all_goals try simp only at h)
        symGoals loops calls joins stop
      else if let some (_, l) := loops.find? (·.1 == pc) then
        runT `(tactic| have h' := skip_loop_set $l (by decide) (by decide) (by decide) _ _ _ h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, hs, h⟩ := h')
        runT `(tactic| try simp only [R_0, R_1, R_2, R_3, R_4, R_5, R_6, R_7, R_8, R_9, R_10] at hs)
        symOne
      else if let some (_, j) := joins.find? (·.1 == pc) then
        stepTac
        let s ← saveState
        try join j catch _ => s.restore; symGoals loops calls joins stop; return
        symOne
      else
        stepTac; symGoals loops calls joins stop
  join (j : Nat) : TacticM Unit := do
    let J := Syntax.mkNumLit (toString j)
    let n ← mkFreshUserName `j
    let hole (s : String) : TacticM Term := do `(?$(mkIdent (n.appendAfter s)))
    runT `(tactic| have h' := halts_join (J := $J) (r1 := $(← hole "r1")) (f1 := $(← hole "f1"))
      (e1 := $(← hole "e1")) (r2 := $(← hole "r2")) (f2 := $(← hole "f2")) (e2 := $(← hole "e2")) h
      (fun _ h => $(← hole "g1")) (fun _ h => $(← hole "g2")))
    let mut rest := #[]
    for g in ← getGoals do
      let tag ← g.getTag
      if tag == n.appendAfter "g1" || tag == n.appendAfter "g2" then
        setGoals [g]
        symGoals loops calls joins (some j)
        let [g'] ← getUnsolvedGoals | throwError "the paths from a branch do not meet at {j}"
        setGoals [g']
        runT `(tactic| exact h)
      else rest := rest.push g
    setGoals (← rest.filterM fun g => not <$> g.isAssigned).toList
    runT `(tactic| (clear h; have h := h'; clear h'))
    runT `(tactic| try simp only [Rite_R, ite_self] at h)
    -- a flag (`pubkeyEq`'s result) is better split on: its paths' facts settle the source's tests
    genIte


syntax "auto_sym " "[" term,* "]" "[" (num " => " num),* "]" (" calls " "[" (term:max term:max),* "]")?
  (" until " num)? : tactic
elab_rules : tactic
  | `(tactic| auto_sym [$ls,*] [$[$bs => $js],*] $[calls [$[$ss $ds],*]]? $[until $u]?) => do
    let cs ← ((ss.getD #[]).zip (ds.getD #[])).mapM fun (sl, dl) => do
      let ty ← instantiateMVars (← inferType (← Term.elabTerm sl none))
      let some q := (ty.getArg! 1).nat? | throwError "not a SlowAt fact: {sl}"
      return (q, (⟨sl⟩ : Term), (⟨dl⟩ : Term))
    let loops ← ls.getElems.mapM fun l => do
      let ty ← instantiateMVars (← inferType (← Term.elabTerm l none))
      let some pc := (ty.getArg! 1).nat? | throwError "not a SkipLoopAt fact: {l}"
      return (pc, (⟨l⟩ : Term))
    symGoals loops cs (bs.zip js |>.map fun (b, j) => (b.getNat, j.getNat)) (u.map (·.getNat))

/-- `Refines Built.b src`, by `auto_sym` from the build's entry, then `src_leaf` at each exit. -/
syntax "refine_auto " ident ident "[" term,* "]" "[" (num " => " num),* "]" (" calls " "[" (term:max term:max),* "]")? :
  tactic
set_option hygiene false in
macro_rules
  | `(tactic| refine_auto $b $ns [$ls,*] [$[$bs => $js],*] $[calls [$[$ss $ds],*]]?) => do
    let entry := mkIdent (`Spec.Built ++ (b.getId.appendAfter "_entry"))
    let insns := mkIdent (`Spec.Built ++ (b.getId.appendAfter "_insns"))
    let ss := ss.getD #[]; let ds := ds.getD #[]
    `(tactic| (apply refines_of_halts; intro env env' r0 hl h; have hsp := hl.2; clear hl
               simp only [start, $entry:ident, start_R] at h; rw [$insns:ident] at h
               auto_sym [$ls,*] [$[$bs => $js],*] calls [$[$ss $ds],*]
               all_goals (obtain ⟨rfl, rfl⟩ := h; src_leaf $ns)))

end Spec
