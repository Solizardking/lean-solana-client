import Sos.Specs
import Sos.CpiContents
import Spec.AutoMem

/-!
# `sosHandler` sees contents, not addresses

`CpiRespects h`: on two memories agreeing from `inputStart` up, two invocations a caller could lay out (`WF`) with
the same contents (`Spec.cpiView`) get the same code from `h`; when it is 0, proposals that agree from `inputStart`
up and the same new length for every account info. This is what `invoke_agree_wf` needs to carry a build's call
and its source's call (laid out in different stack buffers) to the same result; unlike the kit's
`CpiSeesContents` it holds of real handlers (lean-svm's fails the kit's: `not_seesContents_default`).

`sos_respects : CpiRespects (sosHandler pid cs)`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Sos.Cpi
open LeanSVM Spec

/-- An account info as a caller lays it out: in the stack below the accounts, its length word holding its
length, its pointers into the input region with room for their fields (the data: up to 16 KiB read or zeroed). -/
def InfoOk (m : Mem) (i : CpiAccountInfo) : Prop :=
  memReadU64 m (i.infoPtr + 16) = i.dataLen ∧ i.infoPtr.toNat + 56 ≤ inputStart.toNat ∧
  Hi i.keyPtr 32 ∧ Hi i.lamportsPtr 16 ∧ Hi i.ownerPtr 32 ∧ Hi i.dataPtr 16384

/-- An invocation as a caller lays it out: every info `InfoOk`, their length words pairwise apart. -/
def WF (m : Mem) (inv : CpiInvocation) : Prop :=
  (∀ i ∈ inv.infos, InfoOk m i) ∧ inv.infos.Pairwise (fun i j => Apart (i.infoPtr + 16) (j.infoPtr + 16))

def CpiRespects (h : Mem → CpiInvocation → UInt64 × Mem) : Prop :=
  ∀ (m1 m2 : Mem) (inv1 inv2 : CpiInvocation), AgreeHi m1 m2 → WF m1 inv1 → WF m2 inv2 →
    cpiView m1 inv1 = cpiView m2 inv2 →
    (h m1 inv1).1 = (h m2 inv2).1 ∧
    ((h m1 inv1).1 = 0 → AgreeHi (h m1 inv1).2 (h m2 inv2).2 ∧
      newLens (h m1 inv1).2 inv1.infos = newLens (h m2 inv2).2 inv2.infos)

/-! ## Reads in the input region -/

theorem kb_hi {m1 m2 : Mem} (hag : AgreeHi m1 m2) {p : UInt64} {n : Nat} (hp : Hi p n) :
    Kit.bytesAt m1 p n = Kit.bytesAt m2 p n := by
  unfold Kit.bytesAt
  congr 2
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  exact hi_byte hag hp (by simp; omega)

theorem rd_hi {m1 m2 : Mem} (hag : AgreeHi m1 m2) {p : UInt64} {n : Nat} (hp : Hi p n) (hn : 8 ≤ n) :
    Kit.rd m1 p = Kit.rd m2 p := hi_read64 hag hp hn

theorem Hi.mono {p : UInt64} {n : Nat} (h : Hi p n) (w : Nat) (hw : w ≤ n := by decide) : Hi p w :=
  ⟨h.1, by have := h.2; omega⟩

theorem Hi.add {p : UInt64} {n : Nat} (h : Hi p n) (c : UInt64) {w : Nat} (hc : c.toNat + w ≤ n) (hw : 0 < w) :
    Hi (p + c) w := h.off hc hw

theorem agree_iff {m1 m2 : Mem} : Spec.Agree m1 m2 ↔ AgreeHi m1 m2 := by
  constructor
  · intro h x hx; exact h x (by rw [UInt64.le_iff_toNat_le]; simpa [inputStart_toNat] using hx)
  · intro h x hx; exact h x (by rw [UInt64.le_iff_toNat_le] at hx; simpa [inputStart_toNat] using hx)

theorem hi_sw64 {m1 m2 : Mem} (hag : AgreeHi m1 m2) (a v : UInt64) :
    AgreeHi (({ mem := m1 } : SvmState).writeU64 a v).mem (({ mem := m2 } : SvmState).writeU64 a v).mem :=
  AgreeFrom.write64 (a := ({ mem := m1 } : SvmState)) (b := ({ mem := m2 } : SvmState)) (lo := inputStart) hag a v

theorem lo_sw64 {s : SvmState} {a x v : UInt64} (ha : Hi a 8) (hx : x.toNat < inputStart.toNat) :
    (s.writeU64 a v).mem x = s.mem x :=
  Kit.mem_writeU64_outside' s a x v fun k hk e => by
    subst e; obtain ⟨h1, h2⟩ := ha; rw [toNat_add_lt (by omega)] at hx; omega

theorem lo_wbytes {m : Mem} {a x : UInt64} {bs : List UInt8} (ha : Hi a bs.length) (hx : x.toNat < inputStart.toNat) :
    Spec.M.wbytes m a bs x = m x := by
  induction bs generalizing m a with
  | nil => rfl
  | cons b bs ih =>
    simp only [Spec.M.wbytes]
    have h0 : inputStart.toNat ≤ a.toNat := ha.1
    rcases Nat.eq_zero_or_pos bs.length with hk | hk
    · rw [List.length_eq_zero_iff.mp hk]; simp only [Spec.M.wbytes, Spec.M.w8]
      simp [ne_lo_hi hx h0]
    · rw [ih (by simpa using ha.off (c := 1) (w := bs.length) (by simp; omega) hk)]
      simp [Spec.M.w8, ne_lo_hi hx h0]

/-! ## The signer rule reads contents -/

theorem decodeMetas_range (m : Mem) : ∀ (n : Nat) (p : UInt64), Kit.decodeMetas m p n =
    (List.range n).map fun i => Kit.Meta.mk (memReadU64 m (p + 16 * i.toUInt64))
      (m (p + 16 * i.toUInt64 + 8) != 0) (m (p + 16 * i.toUInt64 + 9) != 0)
  | 0, _ => rfl
  | n + 1, p => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Kit.decodeMetas, decodeMetas_range m n (p + 16)]
    congr 1
    · first | (simp; done) | (simp; rfl)
    · apply List.map_congr_left; intro i _
      have e : p + 16 + 16 * i.toUInt64 = p + 16 * (i + 1).toUInt64 := by
        rw [toU_add, UInt64.mul_add, UInt64.add_assoc, UInt64.add_comm 16]; rfl
      first | (simp only [Function.comp, e]; done) | (simp only [Function.comp, e]; rfl)

theorem signerKeys_view (m : Mem) (inv : CpiInvocation) : Kit.signerKeys m inv =
    ((metaView m inv.metasPtr inv.metasLen).filter (fun t => t.2.2 != 0)).map (fun t => (⟨t.1.toArray⟩ : ByteArray)) := by
  unfold Kit.signerKeys metaView
  rw [decodeMetas_range, List.filter_map, List.map_map, List.filter_map, List.map_map]
  rfl

theorem decodeSeedGroup_range (m : Mem) : ∀ (k : Nat) (arr : UInt64), Kit.decodeSeedGroup m arr k =
    (List.range k).map fun j => Kit.bytesAt m (memReadU64 m (arr + 16 * j.toUInt64))
      (min (memReadU64 m (arr + 16 * j.toUInt64 + 8)).toNat 33)
  | 0, _ => rfl
  | k + 1, arr => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Kit.decodeSeedGroup, decodeSeedGroup_range m k (arr + 16)]
    congr 1
    · first | (simp; done) | (simp; rfl)
    · apply List.map_congr_left; intro i _
      have e : arr + 16 + 16 * i.toUInt64 = arr + 16 * (i + 1).toUInt64 := by
        rw [toU_add, UInt64.mul_add, UInt64.add_assoc, UInt64.add_comm 16]; rfl
      first | (simp only [Function.comp, e]; done) | (simp only [Function.comp, e]; rfl)

theorem decodeSeeds_range (m : Mem) : ∀ (n : Nat) (sp : UInt64), Kit.decodeSeeds m sp n =
    (List.range n).map fun i => Kit.decodeSeedGroup m (memReadU64 m (sp + 16 * i.toUInt64))
      (memReadU64 m (sp + 16 * i.toUInt64 + 8)).toNat
  | 0, _ => rfl
  | n + 1, sp => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Kit.decodeSeeds, decodeSeeds_range m n (sp + 16)]
    congr 1
    · first | (simp; done) | (simp; rfl)
    · apply List.map_congr_left; intro i _
      have e : sp + 16 + 16 * i.toUInt64 = sp + 16 * (i + 1).toUInt64 := by
        rw [toU_add, UInt64.mul_add, UInt64.add_assoc, UInt64.add_comm 16]; rfl
      first | (simp only [Function.comp, e]; done) | (simp only [Function.comp, e]; rfl)

theorem kb_trunc (m : Mem) (p : UInt64) (n : Nat) :
    Kit.bytesAt m p (min n 33) = ⟨((Spec.bytesAt m p n).take 33).toArray⟩ := by
  simp only [Kit.bytesAt, Spec.bytesAt, ← List.map_take, List.take_range, Nat.min_comm]

theorem decodeSeeds_view (m : Mem) (inv : CpiInvocation) :
    Kit.decodeSeeds m inv.seedsPtr inv.seedsLen.toNat =
      (seedView m inv.seedsPtr inv.seedsLen).map (fun g => g.map fun l => (⟨(l.take 33).toArray⟩ : ByteArray)) := by
  rw [decodeSeeds_range]; unfold seedView; rw [List.map_map]
  apply List.map_congr_left; intro i _
  simp only [Function.comp, decodeSeedGroup_range, List.map_map]
  apply List.map_congr_left; intro j _
  simp only [Function.comp, kb_trunc]

theorem signersOk_view {pid : ByteArray} {cs : List ByteArray} {m1 m2 : Mem} {inv1 inv2 : CpiInvocation}
    (hv : cpiView m1 inv1 = cpiView m2 inv2) : signersOk pid cs m1 inv1 = signersOk pid cs m2 inv2 ∧
      Kit.signerKeys m1 inv1 = Kit.signerKeys m2 inv2 := by
  simp only [cpiView, Prod.mk.injEq] at hv
  obtain ⟨-, hm, -, -, hs⟩ := hv
  have hk : Kit.signerKeys m1 inv1 = Kit.signerKeys m2 inv2 := by rw [signerKeys_view, signerKeys_view, hm]
  refine ⟨?_, hk⟩
  unfold signersOk; rw [hk, decodeSeeds_view, decodeSeeds_view, hs]

/-! ## The handler's branches -/

/-- The relation `CpiRespects` asks between two answers. -/
def R (x y : UInt64 × Mem) (l1 l2 : List CpiAccountInfo) : Prop :=
  x.1 = y.1 ∧ (x.1 = 0 → AgreeHi x.2 y.2 ∧ newLens x.2 l1 = newLens y.2 l2)

theorem R_fail (m1 m2 : Mem) (l1 l2 : List CpiAccountInfo) : R (1, m1) (1, m2) l1 l2 :=
  ⟨rfl, fun h => by simp at h⟩

/-- What the two sides know: memories agreeing in the input region, infos with the same contents, laid out. -/
structure Ctx (m1 m2 : Mem) (l1 l2 : List CpiAccountInfo) : Prop where
  hag : AgreeHi m1 m2
  hc : l1.map infoView = l2.map infoView
  ok1 : ∀ i ∈ l1, InfoOk m1 i
  ok2 : ∀ i ∈ l2, InfoOk m2 i
  pw1 : l1.Pairwise (fun i j => Apart (i.infoPtr + 16) (j.infoPtr + 16))
  pw2 : l2.Pairwise (fun i j => Apart (i.infoPtr + 16) (j.infoPtr + 16))

theorem Ctx.lens {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) :
    l1.map (·.dataLen) = l2.map (·.dataLen) := by
  have := congrArg (List.map fun v => v.2.2.1) c.hc
  simp only [List.map_map] at this; exact this

theorem infoPtr16 {m : Mem} {i : CpiAccountInfo} (h : InfoOk m i) :
    (i.infoPtr + 16).toNat + 8 ≤ inputStart.toNat := by
  obtain ⟨-, h2, -⟩ := h
  rw [toNat_add_lt (by have := inputStart_toNat; simp; omega)]; simp; omega

/-- Lengths read from a memory unchanged below the accounts: the infos' own. -/
theorem newLens_lo {m M : Mem} {l : List CpiAccountInfo} (hl : ∀ i ∈ l, InfoOk m i)
    (h : ∀ x : UInt64, x.toNat < inputStart.toNat → M x = m x) : newLens M l = l.map (·.dataLen) := by
  unfold newLens
  apply List.map_congr_left
  intro i hi
  rw [read_lo h (infoPtr16 (hl i hi))]; exact (hl i hi).1

def LoEq (M m : Mem) : Prop := ∀ x : UInt64, x.toNat < inputStart.toNat → M x = m x

theorem LoEq.refl (m : Mem) : LoEq m m := fun _ _ => rfl

theorem LoEq.sw64 {s : SvmState} {m : Mem} (h : LoEq s.mem m) {a : UInt64} (ha : Hi a 8) (v : UInt64) :
    LoEq (s.writeU64 a v).mem m := fun x hx => by
  rw [lo_sw64 ha hx]; exact h x hx

theorem LoEq.zero {M m : Mem} (h : LoEq M m) {d : UInt64} {k : Nat} (hd : Hi d k) : LoEq (memZeroBytes M d k) m :=
  fun x hx => by rw [lo_zero hd hx]; exact h x hx

theorem LoEq.wbytes {M m : Mem} (h : LoEq M m) {a : UInt64} {bs : List UInt8} (ha : Hi a bs.length) :
    LoEq (Spec.M.wbytes M a bs) m := fun x hx => by rw [lo_wbytes ha hx]; exact h x hx

theorem hiOf {m : Mem} {i : CpiAccountInfo} (h : InfoOk m i) :
    Hi i.keyPtr 32 ∧ Hi i.lamportsPtr 16 ∧ Hi i.ownerPtr 32 ∧ Hi i.dataPtr 16384 := h.2.2

/-- Every read a branch makes of an info's fields in the input region agrees on the two sides. -/
theorem reads {m1 m2 : Mem} (hag : AgreeHi m1 m2) {i : CpiAccountInfo} (h : InfoOk m1 i) :
    Kit.bytesAt m1 i.keyPtr 32 = Kit.bytesAt m2 i.keyPtr 32 ∧
    Kit.bytesAt m1 i.dataPtr 32 = Kit.bytesAt m2 i.dataPtr 32 ∧
    Kit.bytesAt m1 (i.dataPtr + 32) 32 = Kit.bytesAt m2 (i.dataPtr + 32) 32 ∧
    Kit.bytesAt m1 i.dataPtr 4 = Kit.bytesAt m2 i.dataPtr 4 ∧
    Kit.bytesAt m1 (i.dataPtr + 4) 32 = Kit.bytesAt m2 (i.dataPtr + 4) 32 ∧
    m1 (i.dataPtr + 44) = m2 (i.dataPtr + 44) ∧
    Kit.rd m1 (i.dataPtr + 64) = Kit.rd m2 (i.dataPtr + 64) ∧
    Kit.rd m1 (i.dataPtr + 36) = Kit.rd m2 (i.dataPtr + 36) ∧
    Kit.rd m1 i.lamportsPtr = Kit.rd m2 i.lamportsPtr ∧
    Kit.rd m1 (i.lamportsPtr + 8) = Kit.rd m2 (i.lamportsPtr + 8) := by
  obtain ⟨hk, hl, -, hd⟩ := hiOf h
  refine ⟨kb_hi hag hk, kb_hi hag (hd.mono 32), kb_hi hag (hd.add 32 (by decide) (by decide)),
    kb_hi hag (hd.mono 4), kb_hi hag (hd.add 4 (by decide) (by decide)),
    hi_read8 hag (hd.add 44 (w := 1) (by decide) (by decide)) (by decide),
    rd_hi hag (hd.add 64 (w := 8) (by decide) (by decide)) (Nat.le_refl 8),
    rd_hi hag (hd.add 36 (w := 8) (by decide) (by decide)) (Nat.le_refl 8),
    rd_hi hag hl (by decide), rd_hi hag (hl.add 8 (w := 8) (by decide) (by decide)) (Nat.le_refl 8)⟩

theorem fields {a b : CpiAccountInfo} (h : infoView a = infoView b) :
    b.keyPtr = a.keyPtr ∧ b.lamportsPtr = a.lamportsPtr ∧ b.dataLen = a.dataLen ∧ b.dataPtr = a.dataPtr ∧
    b.ownerPtr = a.ownerPtr ∧ b.isSigner = a.isSigner ∧ b.isWritable = a.isWritable := by
  simp only [infoView, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm⟩

/-- Two moves of words in the input region, the same on both sides. -/
theorem R_two {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) {C1 C2 : Prop} [Decidable C1]
    [Decidable C2] (hC : C1 ↔ C2) {a b v1 v2 : UInt64} (ha : Hi a 8) (hb : Hi b 8) :
    R (if C1 then (0, (({ mem := m1 } : SvmState).writeU64 a v1).writeU64 b v2 |>.mem) else (1, m1))
      (if C2 then (0, (({ mem := m2 } : SvmState).writeU64 a v1).writeU64 b v2 |>.mem) else (1, m2)) l1 l2 := by
  by_cases h1 : C1
  · have h2 := hC.mp h1
    rw [if_pos h1, if_pos h2]
    refine ⟨rfl, fun _ => ⟨AgreeFrom.write64 (AgreeFrom.write64 (a := ({ mem := m1 } : SvmState))
      (b := ({ mem := m2 } : SvmState)) (lo := inputStart) c.hag a v1) b v2, ?_⟩⟩
    dsimp only
    rw [newLens_lo c.ok1 (((LoEq.refl m1).sw64 (s := { mem := m1 }) ha v1).sw64 hb v2),
      newLens_lo c.ok2 (((LoEq.refl m2).sw64 (s := { mem := m2 }) ha v1).sw64 hb v2), c.lens]
  · have h2 : ¬ C2 := fun h => h1 (hC.mpr h)
    rw [if_neg h1, if_neg h2]; exact R_fail _ _ _ _

theorem hiD {m : Mem} {i : CpiAccountInfo} (h : InfoOk m i) (c : UInt64) (hc : c.toNat + 8 ≤ 16384 := by decide) :
    Hi (i.dataPtr + c) 8 := (hiOf h).2.2.2.add c hc (by decide)

theorem hiL {m : Mem} {i : CpiAccountInfo} (h : InfoOk m i) : Hi i.lamportsPtr 8 := (hiOf h).2.1.mono 8

theorem R_tc {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) (sk : List ByteArray) (d : List UInt8) :
    R (tcBr sk d m1 l1) (tcBr sk d m2 l2) l1 l2 := by
  have hc := c.hc
  rcases l1 with _ | ⟨a1, _ | ⟨b1, _ | ⟨c1, _ | ⟨d1, r1⟩⟩⟩⟩ <;>
  rcases l2 with _ | ⟨a2, _ | ⟨b2, _ | ⟨c2, _ | ⟨d2, r2⟩⟩⟩⟩ <;>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, false_and, and_false] at hc <;>
  try exact R_fail _ _ _ _
  obtain ⟨ha, hb, hcc, hd, -⟩ := hc
  obtain ⟨ka, la, -, dpa, oa, sa, wa⟩ := fields ha
  obtain ⟨kb, lb', -, dpb, ob, sb, wb⟩ := fields hb
  obtain ⟨kc, lc, dlc, dpc, oc, sc, wc⟩ := fields hcc
  obtain ⟨kd, ld, -, dpd, od, sd, wd⟩ := fields hd
  have dla : a2.dataLen = a1.dataLen := (fields ha).2.2.1
  have oa1 := c.ok1 a1 (by simp); have ob1 := c.ok1 b1 (by simp)
  have oc1 := c.ok1 c1 (by simp); have od1 := c.ok1 d1 (by simp)
  obtain ⟨ra1, ra2, ra3, -, -, -, ra7, -, -, -⟩ := reads c.hag oa1
  obtain ⟨rb1, -, -, -, -, rb6, -, -, -, -⟩ := reads c.hag ob1
  obtain ⟨rc1, rc2, -, -, -, -, rc7, -, -, -⟩ := reads c.hag oc1
  obtain ⟨rd1, -, -, -, -, -, -, -, -, -⟩ := reads c.hag od1
  have hiff : tcCond sk m1 (le64 d 1) (lb d 9) a1 b1 c1 d1 ↔ tcCond sk m2 (le64 d 1) (lb d 9) a2 b2 c2 d2 := by
    simp only [tcCond, keyB, Apart, ka, kb, kc, kd, dpa, dpb, dpc, dpd, wa, wc, dla, dlc, ra1, ra2, ra3, ra7, rb1,
      rb6, rc1, rc2, rc7, rd1]
  simp only [tcBr, moveOut, dpa, dpc, ra7, rc7]
  exact R_two c hiff (hiD oa1 64) (hiD oc1 64)

theorem R_tt {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) (sk : List ByteArray) (d : List UInt8) :
    R (ttBr sk d m1 l1) (ttBr sk d m2 l2) l1 l2 := by
  have hc := c.hc
  rcases l1 with _ | ⟨a1, _ | ⟨b1, _ | ⟨c1, r1⟩⟩⟩ <;>
  rcases l2 with _ | ⟨a2, _ | ⟨b2, _ | ⟨c2, r2⟩⟩⟩ <;>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, false_and, and_false] at hc <;>
  try exact R_fail _ _ _ _
  obtain ⟨ha, hb, hcc, -⟩ := hc
  obtain ⟨ka, la, dla, dpa, oa, sa, wa⟩ := fields ha
  obtain ⟨kb, lb', dlb, dpb, ob, sb, wb⟩ := fields hb
  obtain ⟨kc, lc, dlc, dpc, oc, sc, wc⟩ := fields hcc
  have oa1 := c.ok1 a1 (by simp); have ob1 := c.ok1 b1 (by simp); have oc1 := c.ok1 c1 (by simp)
  obtain ⟨ra1, ra2, ra3, -, -, -, ra7, -, -, -⟩ := reads c.hag oa1
  obtain ⟨rb1, rb2, -, -, -, -, rb7, -, -, -⟩ := reads c.hag ob1
  obtain ⟨rc1, -, -, -, -, -, -, -, -, -⟩ := reads c.hag oc1
  have hiff : ttCond sk m1 (le64 d 1) a1 b1 c1 ↔ ttCond sk m2 (le64 d 1) a2 b2 c2 := by
    simp only [ttCond, keyB, Apart, ka, kb, kc, dpa, dpb, dpc, wa, wb, dla, dlb, ra1, ra2, ra3, ra7, rb1, rb2, rb7,
      rc1]
  simp only [ttBr, moveOut, dpa, dpb, ra7, rb7]
  exact R_two c hiff (hiD oa1 64) (hiD ob1 64)

theorem R_mt {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) (sk : List ByteArray) (d : List UInt8) :
    R (mtBr sk d m1 l1) (mtBr sk d m2 l2) l1 l2 := by
  have hc := c.hc
  rcases l1 with _ | ⟨a1, _ | ⟨b1, _ | ⟨c1, r1⟩⟩⟩ <;>
  rcases l2 with _ | ⟨a2, _ | ⟨b2, _ | ⟨c2, r2⟩⟩⟩ <;>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, false_and, and_false] at hc <;>
  try exact R_fail _ _ _ _
  obtain ⟨ha, hb, hcc, -⟩ := hc
  obtain ⟨ka, la, dla, dpa, oa, sa, wa⟩ := fields ha
  obtain ⟨kb, lb', dlb, dpb, ob, sb, wb⟩ := fields hb
  obtain ⟨kc, lc, dlc, dpc, oc, sc, wc⟩ := fields hcc
  have oa1 := c.ok1 a1 (by simp); have ob1 := c.ok1 b1 (by simp); have oc1 := c.ok1 c1 (by simp)
  obtain ⟨ra1, -, -, ra4, ra5, -, -, ra8, -, -⟩ := reads c.hag oa1
  obtain ⟨rb1, rb2, -, -, -, -, rb7, -, -, -⟩ := reads c.hag ob1
  obtain ⟨rc1, -, -, -, -, -, -, -, -, -⟩ := reads c.hag oc1
  have hiff : mtCond sk m1 (le64 d 1) a1 b1 c1 ↔ mtCond sk m2 (le64 d 1) a2 b2 c2 := by
    simp only [mtCond, keyB, Apart, ka, kb, kc, dpa, dpb, dpc, wa, wb, dla, dlb, ra1, ra4, ra5, ra8, rb1, rb2, rb7,
      rc1]
  simp only [mtBr, addOut, dpa, dpb, ra8, rb7]
  exact R_two c hiff (hiD oa1 36) (hiD ob1 64)

theorem R_bn {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) (sk : List ByteArray) (d : List UInt8) :
    R (bnBr sk d m1 l1) (bnBr sk d m2 l2) l1 l2 := by
  have hc := c.hc
  rcases l1 with _ | ⟨a1, _ | ⟨b1, _ | ⟨c1, r1⟩⟩⟩ <;>
  rcases l2 with _ | ⟨a2, _ | ⟨b2, _ | ⟨c2, r2⟩⟩⟩ <;>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, false_and, and_false] at hc <;>
  try exact R_fail _ _ _ _
  obtain ⟨ha, hb, hcc, -⟩ := hc
  obtain ⟨ka, la, dla, dpa, oa, sa, wa⟩ := fields ha
  obtain ⟨kb, lb', dlb, dpb, ob, sb, wb⟩ := fields hb
  obtain ⟨kc, lc, dlc, dpc, oc, sc, wc⟩ := fields hcc
  have oa1 := c.ok1 a1 (by simp); have ob1 := c.ok1 b1 (by simp); have oc1 := c.ok1 c1 (by simp)
  obtain ⟨ra1, ra2, ra3, -, -, -, ra7, -, -, -⟩ := reads c.hag oa1
  obtain ⟨rb1, -, -, -, -, -, -, rb8, -, -⟩ := reads c.hag ob1
  obtain ⟨rc1, -, -, -, -, -, -, -, -, -⟩ := reads c.hag oc1
  have hiff : bnCond sk m1 (le64 d 1) a1 b1 c1 ↔ bnCond sk m2 (le64 d 1) a2 b2 c2 := by
    simp only [bnCond, keyB, Apart, ka, kb, kc, dpa, dpb, dpc, wa, wb, dla, dlb, ra1, ra2, ra3, ra7, rb1, rb8, rc1]
  simp only [bnBr, subOut, dpa, dpb, ra7, rb8]
  exact R_two c hiff (hiD oa1 64) (hiD ob1 36)

theorem R_st {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) (sk : List ByteArray) (d : List UInt8) :
    R (stBr sk d m1 l1) (stBr sk d m2 l2) l1 l2 := by
  have hc := c.hc
  rcases l1 with _ | ⟨a1, _ | ⟨b1, r1⟩⟩ <;>
  rcases l2 with _ | ⟨a2, _ | ⟨b2, r2⟩⟩ <;>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, false_and, and_false] at hc <;>
  try exact R_fail _ _ _ _
  obtain ⟨ha, hb, -⟩ := hc
  obtain ⟨ka, la, dla, dpa, oa, sa, wa⟩ := fields ha
  obtain ⟨kb, lb', dlb, dpb, ob, sb, wb⟩ := fields hb
  have oa1 := c.ok1 a1 (by simp); have ob1 := c.ok1 b1 (by simp)
  obtain ⟨ra1, -, -, -, -, -, -, -, ra9, -⟩ := reads c.hag oa1
  obtain ⟨rb1, -, -, -, -, -, -, -, rb9, -⟩ := reads c.hag ob1
  have hiff : stCond sk m1 (le64 d 4) a1 b1 ↔ stCond sk m2 (le64 d 4) a2 b2 := by
    simp only [stCond, keyB, Apart, ka, kb, la, lb', wa, wb, ra1, ra9, rb1, rb9]
  simp only [stBr, moveOut, la, lb', ra9, rb9]
  exact R_two c hiff (hiL oa1) (hiL ob1)

/-! ## Allocation: a length word written in the stack -/

theorem rd_after_low {s : SvmState} {q r v : UInt64} (hq : q.toNat + 8 ≤ inputStart.toNat)
    (hr : r.toNat + 8 ≤ inputStart.toNat) (hap : Apart q r) : memReadU64 (s.writeU64 q v).mem r = memReadU64 s.mem r := by
  have hI := inputStart_toNat
  have eq8 : (q + 8).toNat = q.toNat + 8 := toNat_add_lt (by simp; omega)
  have er8 : (r + 8).toNat = r.toNat + 8 := toNat_add_lt (by simp; omega)
  refine Kit.readU64_writeU64_disjoint s q r v ?_ ?_ ?_
  · rcases hap with h | h
    · left; rw [UInt64.le_iff_toNat_le, eq8]; exact h
    · right; rw [UInt64.le_iff_toNat_le, er8]; exact h
  · rw [UInt64.le_iff_toNat_le]; simp; omega
  · rw [UInt64.le_iff_toNat_le]; simp; omega

theorem rd_after_same (s : SvmState) (q v : UInt64) : memReadU64 (s.writeU64 q v).mem q = v :=
  Kit.readU64_writeU64_same s q v

theorem alloc_lo {M : Mem} {v : UInt64} {a : CpiAccountInfo} (hv : v.toNat ≤ 10240) (ha : Hi a.lamportsPtr 16)
    (hd : Hi a.dataPtr 16384) :
    LoEq (allocOut M v a) (({ mem := M } : SvmState).writeU64 (a.infoPtr + 16) v).mem := by
  unfold allocOut
  exact ((LoEq.refl _).sw64 (ha.add 8 (w := 8) (by decide) (by decide)) v).zero (hd.mono _ (by omega))

theorem alloc_agree {M1 M2 : Mem} (hag : AgreeHi M1 M2) {v : UInt64} {a1 a2 : CpiAccountInfo}
    (h1 : (a1.infoPtr + 16).toNat + 8 ≤ inputStart.toNat) (h2 : (a2.infoPtr + 16).toNat + 8 ≤ inputStart.toNat)
    (hl : a2.lamportsPtr = a1.lamportsPtr) (hd : a2.dataPtr = a1.dataPtr) :
    AgreeHi (allocOut M1 v a1) (allocOut M2 v a2) := by
  unfold allocOut
  rw [hl, hd]
  refine hi_zero ?_ _ _
  refine AgreeFrom.write64 (lo := inputStart) ?_ _ _
  exact AgreeFrom.write64_right (AgreeFrom.write64_left (a := ({ mem := M1 } : SvmState))
    (b := ({ mem := M2 } : SvmState)) hag v h1) v h2

theorem lens_rest {m M : Mem} {q v : UInt64} {rest : List CpiAccountInfo} (hM : LoEq M m)
    (hq : q.toNat + 8 ≤ inputStart.toNat) (hok : ∀ j ∈ rest, InfoOk m j)
    (hap : ∀ j ∈ rest, Apart q (j.infoPtr + 16)) :
    rest.map (fun j => memReadU64 (({ mem := M } : SvmState).writeU64 q v).mem (j.infoPtr + 16)) =
      rest.map (·.dataLen) := by
  apply List.map_congr_left; intro j hj
  rw [rd_after_low hq (infoPtr16 (hok j hj)) (hap j hj)]
  show memReadU64 M _ = _
  rw [read_lo hM (infoPtr16 (hok j hj))]; exact (hok j hj).1

theorem Apart.symm {a b : UInt64} (h : Apart a b) : Apart b a := Or.symm h

theorem newLens_alloc_head {m : Mem} {v : UInt64} {a : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hv : v.toNat ≤ 10240) (oa : InfoOk m a) (ok : ∀ j ∈ rest, InfoOk m j)
    (pw : ∀ j ∈ rest, Apart (a.infoPtr + 16) (j.infoPtr + 16)) :
    newLens (allocOut m v a) (a :: rest) = v :: rest.map (·.dataLen) := by
  have hlo := alloc_lo (M := m) hv (hiOf oa).2.1 (hiOf oa).2.2.2
  show (a :: rest).map (fun i => memReadU64 (allocOut m v a) (i.infoPtr + 16)) = _
  rw [List.map_cons]
  congr 1
  · rw [read_lo hlo (infoPtr16 oa)]; exact rd_after_same _ _ _
  · rw [← lens_rest (LoEq.refl m) (infoPtr16 oa) ok pw (v := v)]
    apply List.map_congr_left; intro j hj
    exact read_lo hlo (infoPtr16 (ok j hj))

theorem R_al {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) (sk : List ByteArray) (d : List UInt8) :
    R (alBr sk d m1 l1) (alBr sk d m2 l2) l1 l2 := by
  have hc := c.hc
  rcases l1 with _ | ⟨a1, r1⟩ <;> rcases l2 with _ | ⟨a2, r2⟩ <;>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, false_and, and_false] at hc <;>
  try exact R_fail _ _ _ _
  obtain ⟨ha, hr⟩ := hc
  obtain ⟨ka, la, dla, dpa, oa, sa, wa⟩ := fields ha
  have oa1 := c.ok1 a1 (by simp); have oa2 := c.ok2 a2 (by simp)
  obtain ⟨ra1, -⟩ := reads c.hag oa1
  have hiff : alCond sk m1 (le64 d 4) a1 ↔ alCond sk m2 (le64 d 4) a2 := by
    simp only [alCond, keyB, ka, wa, dla, ra1]
  simp only [alBr]
  by_cases h1 : alCond sk m1 (le64 d 4) a1
  · have h2 := hiff.mp h1
    rw [if_pos h1, if_pos h2]
    refine ⟨rfl, fun _ => ?_⟩
    have hv : (le64 d 4).toNat ≤ 10240 := by have := h1.2.2.2; rw [UInt64.le_iff_toNat_le] at this; simpa using this
    dsimp only
    by_cases hz : le64 d 4 = 0
    · rw [if_pos hz, if_pos hz]
      exact ⟨c.hag, by rw [newLens_lo c.ok1 (LoEq.refl _), newLens_lo c.ok2 (LoEq.refl _), c.lens]⟩
    · rw [if_neg hz, if_neg hz]
      refine ⟨alloc_agree c.hag (infoPtr16 oa1) (infoPtr16 oa2) la dpa, ?_⟩
      have p1 := List.pairwise_cons.mp c.pw1; have p2 := List.pairwise_cons.mp c.pw2
      rw [newLens_alloc_head hv oa1 (fun j hj => c.ok1 j (by simp [hj])) p1.1,
        newLens_alloc_head hv oa2 (fun j hj => c.ok2 j (by simp [hj])) p2.1]
      have := congrArg List.tail c.lens; simp only [List.map_cons, List.tail_cons] at this; rw [this]
  · have h2 : ¬ alCond sk m2 (le64 d 4) a2 := fun h => h1 (hiff.mpr h)
    rw [if_neg h1, if_neg h2]; exact R_fail _ _ _ _

theorem LoEq.trans {A B C : Mem} (h1 : LoEq A B) (h2 : LoEq B C) : LoEq A C := fun x hx => (h1 x hx).trans (h2 x hx)

theorem moveOut_lo {m : Mem} {amt a b : UInt64} (ha : Hi a 8) (hb : Hi b 8) : LoEq (moveOut m amt a b) m :=
  ((LoEq.refl m).sw64 (s := { mem := m }) ha _).sw64 hb _

theorem lens_w {m M W : Mem} {q v : UInt64} {l : List CpiAccountInfo} (hM : LoEq M m)
    (hW : LoEq W (({ mem := M } : SvmState).writeU64 q v).mem) (hq : q.toNat + 8 ≤ inputStart.toNat)
    (ok : ∀ j ∈ l, InfoOk m j) (hap : ∀ j ∈ l, Apart q (j.infoPtr + 16)) :
    l.map (fun j => memReadU64 W (j.infoPtr + 16)) = l.map (·.dataLen) := by
  rw [← lens_rest hM hq ok hap (v := v)]
  apply List.map_congr_left; intro j hj
  exact read_lo hW (infoPtr16 (ok j hj))

theorem newLens_ca {m M W : Mem} {v : UInt64} {f n : CpiAccountInfo} {rest : List CpiAccountInfo} (hM : LoEq M m)
    (hW : LoEq W (({ mem := M } : SvmState).writeU64 (n.infoPtr + 16) v).mem) (of : InfoOk m f) (on : InfoOk m n)
    (ok : ∀ j ∈ rest, InfoOk m j) (pw : (f :: n :: rest).Pairwise (fun i j => Apart (i.infoPtr + 16) (j.infoPtr + 16))) :
    newLens W (f :: n :: rest) = f.dataLen :: v :: rest.map (·.dataLen) := by
  obtain ⟨pf, pn⟩ := List.pairwise_cons.mp pw
  obtain ⟨pn, -⟩ := List.pairwise_cons.mp pn
  show (f :: n :: rest).map (fun i => memReadU64 W (i.infoPtr + 16)) = _
  rw [List.map_cons, List.map_cons]
  congr 1
  · have := lens_w hM hW (infoPtr16 on) (l := [f]) (by simpa using of) (by simpa using (pf n (by simp)).symm)
    simpa using this
  · congr 1
    · rw [read_lo hW (infoPtr16 on)]; exact rd_after_same _ _ _
    · exact lens_w hM hW (infoPtr16 on) ok pn

theorem R_ca {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) (sk : List ByteArray) (d : List UInt8) :
    R (caBr sk d m1 l1) (caBr sk d m2 l2) l1 l2 := by
  have hc := c.hc
  rcases l1 with _ | ⟨a1, _ | ⟨b1, r1⟩⟩ <;>
  rcases l2 with _ | ⟨a2, _ | ⟨b2, r2⟩⟩ <;>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, false_and, and_false] at hc <;>
  try exact R_fail _ _ _ _
  obtain ⟨ha, hb, hr⟩ := hc
  obtain ⟨ka, la, dla, dpa, oa, sa, wa⟩ := fields ha
  obtain ⟨kb, lb', dlb, dpb, ob, sb, wb⟩ := fields hb
  have oa1 := c.ok1 a1 (by simp); have ob1 := c.ok1 b1 (by simp)
  have oa2 := c.ok2 a2 (by simp); have ob2 := c.ok2 b2 (by simp)
  obtain ⟨ra1, -, -, -, -, -, -, -, ra9, -⟩ := reads c.hag oa1
  obtain ⟨rb1, -, -, -, -, -, -, -, rb9, rb10⟩ := reads c.hag ob1
  have hiff : caCond sk m1 (le64 d 4) (le64 d 12) a1 b1 ↔ caCond sk m2 (le64 d 4) (le64 d 12) a2 b2 := by
    simp only [caCond, keyB, Apart, ka, kb, la, lb', wa, wb, dlb, ra1, ra9, rb1, rb9, rb10]
  simp only [caBr]
  by_cases h1 : caCond sk m1 (le64 d 4) (le64 d 12) a1 b1
  · have h2 := hiff.mp h1
    rw [if_pos h1, if_pos h2]
    refine ⟨rfl, fun _ => ?_⟩
    have hv : (le64 d 12).toNat ≤ 10240 := by
      have := h1.2.2.2.2.2.2.2.1; rw [UInt64.le_iff_toNat_le] at this; simpa using this
    dsimp only
    have hmv : AgreeHi (moveOut m1 (le64 d 4) a1.lamportsPtr b1.lamportsPtr)
        (moveOut m2 (le64 d 4) a2.lamportsPtr b2.lamportsPtr) := by
      simp only [moveOut, la, lb', ra9, rb9]
      exact AgreeFrom.write64 (AgreeFrom.write64 (a := ({ mem := m1 } : SvmState))
        (b := ({ mem := m2 } : SvmState)) (lo := inputStart) c.hag _ _) _ _
    have hob : Hi b1.ownerPtr ((d.drop 20).take 32).length := (hiOf ob1).2.2.1.mono _ (by simp; omega)
    have hob2 : Hi b2.ownerPtr ((d.drop 20).take 32).length := (hiOf ob2).2.2.1.mono _ (by simp; omega)
    refine ⟨?_, ?_⟩
    · rw [ob]
      exact agree_iff.mp (Spec.agree_wbytes rfl rfl (agree_iff.mpr
        (alloc_agree hmv (infoPtr16 ob1) (infoPtr16 ob2) lb' dpb)))
    · have W1 := (LoEq.refl _).wbytes (M := allocOut (moveOut m1 (le64 d 4) a1.lamportsPtr b1.lamportsPtr)
        (le64 d 12) b1) hob |>.trans (alloc_lo hv (hiOf ob1).2.1 (hiOf ob1).2.2.2)
      have W2 := (LoEq.refl _).wbytes (M := allocOut (moveOut m2 (le64 d 4) a2.lamportsPtr b2.lamportsPtr)
        (le64 d 12) b2) hob2 |>.trans (alloc_lo hv (hiOf ob2).2.1 (hiOf ob2).2.2.2)
      rw [newLens_ca (moveOut_lo (hiL oa1) (hiL ob1)) W1 oa1 ob1 (fun j hj => c.ok1 j (by simp [hj])) c.pw1,
        newLens_ca (moveOut_lo (hiL oa2) (hiL ob2)) W2 oa2 ob2 (fun j hj => c.ok2 j (by simp [hj])) c.pw2]
      have := congrArg (fun l => l.tail.tail) c.lens; simp only [List.map_cons, List.tail_cons] at this
      rw [this, dla]
  · have h2 : ¬ caCond sk m2 (le64 d 4) (le64 d 12) a2 b2 := fun h => h1 (hiff.mpr h)
    rw [if_neg h1, if_neg h2]; exact R_fail _ _ _ _

/-! ## The whole handler -/

theorem R_memo {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) (v2 : Bool) (sk : List ByteArray)
    (nm : Nat) (d : List UInt8) : R (memoCore v2 sk nm d m1) (memoCore v2 sk nm d m2) l1 l2 := by
  unfold memoCore
  split
  · refine ⟨rfl, fun _ => ⟨c.hag, ?_⟩⟩
    rw [newLens_lo c.ok1 (fun _ _ => rfl), newLens_lo c.ok2 (fun _ _ => rfl)]; exact c.lens
  · exact R_fail _ _ _ _

theorem R_core {m1 m2 : Mem} {l1 l2 : List CpiAccountInfo} (c : Ctx m1 m2 l1 l2) (pk : Key4) (sk : List ByteArray)
    (nm : Nat) (d : List UInt8) : R (core pk sk nm d m1 l1) (core pk sk nm d m2 l2) l1 l2 := by
  unfold core
  split
  · unfold systemCore; repeat' split
    all_goals first | exact R_fail _ _ _ _ | exact R_st c sk d | exact R_ca c sk d | exact R_al c sk d
  split
  · unfold tokenCore; repeat' split
    all_goals first | exact R_fail _ _ _ _ | exact R_tc c sk d | exact R_tt c sk d | exact R_mt c sk d | exact R_bn c sk d
  split
  · exact R_memo c _ _ _ _
  split
  · exact R_memo c _ _ _ _
  · exact R_fail _ _ _ _

/-- Discharged: our handler answers from contents only. -/
theorem sos_respects (pid : ByteArray) (cs : List ByteArray) : CpiRespects (sosHandler pid cs) := by
  intro m1 m2 inv1 inv2 hag w1 w2 hv
  obtain ⟨ho, hk⟩ := signersOk_view (pid := pid) (cs := cs) hv
  have hv' := hv
  simp only [cpiView, Prod.mk.injEq] at hv'
  obtain ⟨hp, hmv, hd, hi, -⟩ := hv'
  have hn : inv1.metasLen.toNat = inv2.metasLen.toNat := by
    have := congrArg List.length hmv; simpa [metaView] using this
  have c : Ctx m1 m2 inv1.infos inv2.infos := ⟨hag, hi, w1.1, w2.1, w1.2, w2.2⟩
  have key : R (sosHandler pid cs m1 inv1) (sosHandler pid cs m2 inv2) inv1.infos inv2.infos := by
    unfold sosHandler
    rw [ho, hk, hp, hd, hn]
    split
    · exact R_core c _ _ _ _
    · exact R_fail _ _ _ _
  exact key

/-- `Spec.invoke_agree` for a handler that `CpiRespects`, on invocations laid out as callers do. -/
theorem invoke_agree_wf {s1 s2 : SvmState} {ix1 ip1 il1 sp1 sl1 ix2 ip2 il2 sp2 sl2 : UInt64}
    (hH : CpiRespects s1.cpiHandler) (hh : s1.cpiHandler = s2.cpiHandler) (hag : AgreeFrom inputStart s1 s2)
    (hpre : (ix1 == 0 || (il1 != 0 && ip1 == 0) || il1 > 255) = (ix2 == 0 || (il2 != 0 && ip2 == 0) || il2 > 255))
    (hv : cpiView s1.mem (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1) =
      cpiView s2.mem (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2))
    (hw1 : WF s1.mem (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1))
    (hw2 : WF s2.mem (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2)) :
    ∃ rc t1 t2, sysInvokeSignedC ix1 ip1 il1 sp1 sl1 s1 = .ok rc t1 ∧ sysInvokeSignedC ix2 ip2 il2 sp2 sl2 s2 = .ok rc t2 ∧
      AgreeFrom inputStart t1 t2 ∧ { s1 with mem := t1.mem } = t1 ∧ { s2 with mem := t2.mem } = t2 := by
  have hs1 : ∀ i ∈ (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat :=
    fun i hi => by have := (hw1.1 i hi).2.1; omega
  have hs2 : ∀ i ∈ (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat :=
    fun i hi => by have := (hw2.1 i hi).2.1; omega
  unfold sysInvokeSignedC
  rw [hpre]
  split
  · exact ⟨1, s1, s2, rfl, rfl, hag, rfl, rfl⟩
  · obtain ⟨hrc, hrest⟩ := hH s1.mem s2.mem _ _ hag hw1 hw2 hv
    have hv4 := congrArg (fun x => x.2.2.2.1) hv
    have key : ∀ r1 r2 : UInt64 × (UInt64 → UInt8), r1.1 = r2.1 →
        (r1.1 = 0 → (∀ a : UInt64, inputStart.toNat ≤ a.toNat → r1.2 a = r2.2 a) ∧
          newLens r1.2 (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1).infos =
            newLens r2.2 (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2).infos) →
        ∃ rc t1 t2,
          (if (r1.1 != 0) = true then SvmStep.ok r1.1 s1 else SvmStep.ok 0 { s1 with mem := (fun a =>
            if (cpiAddrWritable r1.2 (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1).infos a = true) then r1.2 a
            else s1.mem a) }) = .ok rc t1 ∧
          (if (r2.1 != 0) = true then SvmStep.ok r2.1 s2 else SvmStep.ok 0 { s2 with mem := (fun a =>
            if (cpiAddrWritable r2.2 (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2).infos a = true) then r2.2 a
            else s2.mem a) }) = .ok rc t2 ∧
          AgreeFrom inputStart t1 t2 ∧ { s1 with mem := t1.mem } = t1 ∧ { s2 with mem := t2.mem } = t2 := by
      rintro ⟨rc1, p1⟩ ⟨rc2, p2⟩ hrc hrest
      simp only at hrc hrest ⊢
      subst hrc
      split
      · exact ⟨_, s1, s2, rfl, rfl, hag, rfl, rfl⟩
      · rename_i hne
        obtain ⟨hmem, hlen⟩ := hrest (by simpa using hne)
        refine ⟨0, _, _, rfl, rfl, ?_, rfl, rfl⟩
        intro a ha
        simp only
        rw [addrWritable_eq ha _ _ hv4 hlen hs1 hs2]
        split
        · exact hmem a ha
        · exact hag a ha
    exact key _ _ (hrc.trans (by rw [hh])) (fun h0 => by
      obtain ⟨hm, hl⟩ := hrest h0
      exact ⟨fun a ha => (hm a ha).trans (by rw [hh]), hl.trans (by rw [hh])⟩)

end Sos.Cpi
