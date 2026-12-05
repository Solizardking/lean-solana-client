import Spec.Cpi

/-!
# Raw-memory lemmas (Musebook Solana Kit)

Reads and writes of lean-svm's raw byte maps (`memReadU64`, `memWriteU64`, `memCopyBytes`, `memZeroBytes`), as a
CPI handler uses them: agreement from `inputStart` up, reads through an invocation's contents (`bytesAt`), and
writes in the input region that leave the stack alone. Standard axioms only; no `bv_decide`, no `native_decide`.
-/

namespace Sos.Cpi
open LeanSVM Spec

abbrev Mem := UInt64 → UInt8

/-- Two memories agree from `inputStart` (0x400000000, the accounts) up. -/
def AgreeHi (m1 m2 : Mem) : Prop := ∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1 a = m2 a

/-- `p` and the `n` bytes from it lie in the input region, with no wrap past 2^64. -/
def Hi (p : UInt64) (n : Nat) : Prop := inputStart.toNat ≤ p.toNat ∧ p.toNat + n ≤ 2 ^ 64

theorem inputStart_toNat : inputStart.toNat = 17179869184 := rfl

theorem AgreeHi.symm {m1 m2 : Mem} (h : AgreeHi m1 m2) : AgreeHi m2 m1 := fun a ha => (h a ha).symm
theorem AgreeHi.trans {m1 m2 m3 : Mem} (h : AgreeHi m1 m2) (h' : AgreeHi m2 m3) : AgreeHi m1 m3 :=
  fun a ha => (h a ha).trans (h' a ha)

theorem toNat_add_lt {p k : UInt64} (h : p.toNat + k.toNat < 2 ^ 64) : (p + k).toNat = p.toNat + k.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem Hi.off {p : UInt64} {n : Nat} (h : Hi p n) {c : UInt64} {w : Nat} (hc : c.toNat + w ≤ n) (hw : 0 < w) :
    Hi (p + c) w := by
  obtain ⟨h1, h2⟩ := h
  have e := toNat_add_lt (p := p) (k := c) (by omega)
  exact ⟨by omega, by omega⟩

theorem read32_congr2 {m1 m2 : Mem} {p1 p2 : UInt64} (h : ∀ k : UInt64, k.toNat < 4 → m1 (p1 + k) = m2 (p2 + k)) :
    memReadU32 m1 p1 = memReadU32 m2 p2 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [UInt64.add_zero] at h0
  simp only [memReadU32, h0, h1, h2, h3]

theorem read64_congr2 {m1 m2 : Mem} {p1 p2 : UInt64} (h : ∀ k : UInt64, k.toNat < 8 → m1 (p1 + k) = m2 (p2 + k)) :
    memReadU64 m1 p1 = memReadU64 m2 p2 := by
  unfold memReadU64
  rw [read32_congr2 (fun k hk => h k (by omega)),
    read32_congr2 (p1 := p1 + 4) (p2 := p2 + 4) (fun k hk => by
      rw [UInt64.add_assoc, UInt64.add_assoc]
      exact h (4 + k) (by rw [toNat_add_lt (by simp; omega)]; simp; omega))]

/-- Byte `k` of two equal views. -/
theorem bytes_get {m1 m2 : Mem} {p1 p2 : UInt64} {n : Nat} (h : bytesAt m1 p1 n = bytesAt m2 p2 n) {k : Nat}
    (hk : k < n) : m1 (p1 + k.toUInt64) = m2 (p2 + k.toUInt64) := by
  have := congrArg (fun l => l[k]?) h
  simpa [bytesAt, hk] using this

theorem bytes_off {m1 m2 : Mem} {p1 p2 : UInt64} {n : Nat} (h : bytesAt m1 p1 n = bytesAt m2 p2 n) {c : UInt64}
    {w : Nat} (hc : c.toNat + w ≤ n) : ∀ k : UInt64, k.toNat < w → m1 (p1 + c + k) = m2 (p2 + c + k) := by
  intro k hk
  have := bytes_get h (k := c.toNat + k.toNat) (by omega)
  have e : (c.toNat + k.toNat).toUInt64 = c + k := by
    rw [show (c.toNat + k.toNat).toUInt64 = UInt64.ofNat (c.toNat + k.toNat) from rfl, UInt64.ofNat_add,
      UInt64.ofNat_toNat, UInt64.ofNat_toNat]
  rwa [e, ← UInt64.add_assoc, ← UInt64.add_assoc] at this

theorem view_read8 {m1 m2 : Mem} {p1 p2 : UInt64} {n : Nat} (h : bytesAt m1 p1 n = bytesAt m2 p2 n) {c : UInt64}
    (hc : c.toNat + 1 ≤ n) : m1 (p1 + c) = m2 (p2 + c) := by
  simpa using bytes_off h hc 0 (by decide)

theorem view_read32 {m1 m2 : Mem} {p1 p2 : UInt64} {n : Nat} (h : bytesAt m1 p1 n = bytesAt m2 p2 n) {c : UInt64}
    (hc : c.toNat + 4 ≤ n) : memReadU32 m1 (p1 + c) = memReadU32 m2 (p2 + c) :=
  read32_congr2 (bytes_off h hc)

theorem view_read64 {m1 m2 : Mem} {p1 p2 : UInt64} {n : Nat} (h : bytesAt m1 p1 n = bytesAt m2 p2 n) {c : UInt64}
    (hc : c.toNat + 8 ≤ n) : memReadU64 m1 (p1 + c) = memReadU64 m2 (p2 + c) :=
  read64_congr2 (bytes_off h hc)

theorem hi_byte {m1 m2 : Mem} (hag : AgreeHi m1 m2) {p : UInt64} {n : Nat} (hp : Hi p n) {k : UInt64}
    (hk : k.toNat < n) : m1 (p + k) = m2 (p + k) :=
  hag _ (by obtain ⟨h1, h2⟩ := hp; rw [toNat_add_lt (by omega)]; omega)

theorem hi_read8 {m1 m2 : Mem} (hag : AgreeHi m1 m2) {p : UInt64} {n : Nat} (hp : Hi p n) (hn : 0 < n) :
    m1 p = m2 p := by simpa using hi_byte hag hp (k := 0) (by simpa using hn)

theorem hi_read64 {m1 m2 : Mem} (hag : AgreeHi m1 m2) {p : UInt64} {n : Nat} (hp : Hi p n) (hn : 8 ≤ n) :
    memReadU64 m1 p = memReadU64 m2 p :=
  read64_congr2 fun _ hk => hi_byte hag hp (by omega)

theorem hi_w8 {m1 m2 : Mem} (hag : AgreeHi m1 m2) (a : UInt64) (v : UInt8) :
    AgreeHi (memWriteU8 m1 a v) (memWriteU8 m2 a v) := fun x hx => by
  simp only [memWriteU8]; split
  · rfl
  · exact hag x hx

theorem hi_w64 {m1 m2 : Mem} (hag : AgreeHi m1 m2) (a v : UInt64) :
    AgreeHi (memWriteU64 m1 a v) (memWriteU64 m2 a v) := by
  unfold memWriteU64
  exact hi_w8 (hi_w8 (hi_w8 (hi_w8 (hi_w8 (hi_w8 (hi_w8 (hi_w8 hag _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _

theorem hi_zero {m1 m2 : Mem} (hag : AgreeHi m1 m2) (d : UInt64) (k : Nat) :
    AgreeHi (memZeroBytes m1 d k) (memZeroBytes m2 d k) := by
  induction k generalizing m1 m2 d with
  | zero => exact hag
  | succ k ih => exact ih (hi_w8 hag _ _) _

/-- A copy from the input region to anywhere: memories agreeing there stay agreeing. -/
theorem hi_copy_hi {m1 m2 : Mem} (hag : AgreeHi m1 m2) (d : UInt64) {s : UInt64} {k : Nat} (hs : Hi s k) :
    AgreeHi (memCopyBytes m1 d s k) (memCopyBytes m2 d s k) := by
  induction k generalizing m1 m2 d s with
  | zero => exact hag
  | succ k ih =>
    simp only [memCopyBytes]
    rw [hi_read8 hag hs (by omega)]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact hi_w8 hag _ _
    · exact ih (hi_w8 hag _ _) _ (by simpa using hs.off (c := 1) (w := k) (by simp; omega) hk)

theorem ne_lo_hi {x a : UInt64} (hx : x.toNat < inputStart.toNat) (ha : inputStart.toNat ≤ a.toNat) : x ≠ a := by
  intro e; subst e; omega

/-- Writes at or above `inputStart` leave the stack alone. -/
theorem lo_w8 {m : Mem} {a x : UInt64} {v : UInt8} (ha : inputStart.toNat ≤ a.toNat) (hx : x.toNat < inputStart.toNat) :
    memWriteU8 m a v x = m x := by
  simp [memWriteU8, ne_lo_hi hx ha]

theorem lo_w64 {m : Mem} {a x v : UInt64} (ha : Hi a 8) (hx : x.toNat < inputStart.toNat) :
    memWriteU64 m a v x = m x := by
  have h : ∀ k : UInt64, k.toNat < 8 → inputStart.toNat ≤ (a + k).toNat := fun k hk => by
    obtain ⟨h1, h2⟩ := ha; rw [toNat_add_lt (by omega)]; omega
  have h0 := h 0 (by decide); simp only [UInt64.add_zero] at h0
  simp only [memWriteU64]
  rw [lo_w8 (h 7 (by decide)) hx, lo_w8 (h 6 (by decide)) hx, lo_w8 (h 5 (by decide)) hx, lo_w8 (h 4 (by decide)) hx,
    lo_w8 (h 3 (by decide)) hx, lo_w8 (h 2 (by decide)) hx, lo_w8 (h 1 (by decide)) hx, lo_w8 h0 hx]

theorem lo_zero {m : Mem} {d x : UInt64} {k : Nat} (hd : Hi d k) (hx : x.toNat < inputStart.toNat) :
    memZeroBytes m d k x = m x := by
  induction k generalizing m d with
  | zero => rfl
  | succ k ih =>
    simp only [memZeroBytes]
    have h0 : inputStart.toNat ≤ d.toNat := hd.1
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact lo_w8 h0 hx
    · rw [ih (by simpa using hd.off (c := 1) (w := k) (by simp; omega) hk)]; exact lo_w8 h0 hx

theorem lo_copy {m : Mem} {d s x : UInt64} {k : Nat} (hd : Hi d k) (hx : x.toNat < inputStart.toNat) :
    memCopyBytes m d s k x = m x := by
  induction k generalizing m d s with
  | zero => rfl
  | succ k ih =>
    simp only [memCopyBytes]
    have h0 : inputStart.toNat ≤ d.toNat := hd.1
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact lo_w8 h0 hx
    · rw [ih (by simpa using hd.off (c := 1) (w := k) (by simp; omega) hk)]; exact lo_w8 h0 hx

/-- A copy from the stack (the two sources may lie at different addresses, with the same bytes) into the input
region. -/
theorem hi_copy_lo {m1 m2 : Mem} (hag : AgreeHi m1 m2) {d s1 s2 : UInt64} {k : Nat} (hd : Hi d k)
    (hs1 : s1.toNat + k ≤ inputStart.toNat) (hs2 : s2.toNat + k ≤ inputStart.toNat)
    (hsrc : ∀ j : Nat, j < k → m1 (s1 + j.toUInt64) = m2 (s2 + j.toUInt64)) :
    AgreeHi (memCopyBytes m1 d s1 k) (memCopyBytes m2 d s2 k) := by
  induction k generalizing m1 m2 d s1 s2 with
  | zero => exact hag
  | succ k ih =>
    have hI := inputStart_toNat
    simp only [memCopyBytes]
    have e : m1 s1 = m2 s2 := by simpa using hsrc 0 (by omega)
    rw [e]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact hi_w8 hag _ _
    · have h0 : inputStart.toNat ≤ d.toNat := hd.1
      have e1 := toNat_add_lt (p := s1) (k := 1) (by simp; omega)
      have e2 := toNat_add_lt (p := s2) (k := 1) (by simp; omega)
      refine ih (hi_w8 hag _ _) (by simpa using hd.off (c := 1) (w := k) (by simp; omega) hk)
        (by simp only [UInt64.toNat_one] at e1; omega) (by simp only [UInt64.toNat_one] at e2; omega) (fun j hj => ?_)
      have hj : (j.toUInt64).toNat = j := by simp; omega
      simp only [UInt64.toNat_one] at e1 e2
      have a1 : ((s1 + 1) + j.toUInt64).toNat < inputStart.toNat := by
        rw [toNat_add_lt (by rw [hj]; omega), hj]; omega
      have a2 : ((s2 + 1) + j.toUInt64).toNat < inputStart.toNat := by
        rw [toNat_add_lt (by rw [hj]; omega), hj]; omega
      rw [lo_w8 h0 a1, lo_w8 h0 a2]
      have := hsrc (j + 1) (by omega)
      have ej : (j + 1).toUInt64 = 1 + j.toUInt64 := by
        rw [show (j + 1).toUInt64 = UInt64.ofNat (j + 1) from rfl, UInt64.ofNat_add, UInt64.add_comm]; rfl
      rwa [ej, ← UInt64.add_assoc, ← UInt64.add_assoc] at this

/-- Reads below `inputStart` of a memory changed only at or above it. -/
theorem read_lo {m m' : Mem} (h : ∀ x : UInt64, x.toNat < inputStart.toNat → m' x = m x) {q : UInt64}
    (hq : q.toNat + 8 ≤ inputStart.toNat) : memReadU64 m' q = memReadU64 m q :=
  read64_congr2 fun k hk => h _ (by have := inputStart_toNat; rw [toNat_add_lt (by omega)]; omega)

/-- A write in the stack (below `inputStart`) leaves the input region alone. -/
theorem hi_w64_lo {m1 m2 : Mem} (hag : AgreeHi m1 m2) {a : UInt64} (ha : a.toNat + 8 ≤ inputStart.toNat) (v : UInt64) :
    AgreeHi (memWriteU64 m1 a v) m2 := fun x hx => by
  have h : ∀ k : UInt64, k.toNat < 8 → x ≠ a + k := fun k hk e => by
    subst e; have := inputStart_toNat; rw [toNat_add_lt (by omega)] at hx; omega
  have h0 := h 0 (by decide); simp only [UInt64.add_zero] at h0
  simp [memWriteU64, memWriteU8, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), hag x hx]

end Sos.Cpi
