import Kit.Checks
import Kit.Mem

/-!
# Storing a key

`copyKey dst src` reads the 32-byte key at `src`, then writes it at `dst`: afterwards the key at `dst` is the
key `src` held before, wherever the two lie (reading all four words first makes overlap harmless), and no
byte outside the 32 at `dst` is written. A program stores an authority this way and checks it later with
`requireKey`.
-/

namespace Kit

open LeanSVM

/-- Copy the 32-byte key at `src` to `dst`. -/
@[inline] def copyKey (dst src : Ptr) : SolanaM Unit := do
  let w0 ← rawLoadU64 src
  let w1 ← rawLoadU64 (src + 8)
  let w2 ← rawLoadU64 (src + 16)
  let w3 ← rawLoadU64 (src + 24)
  rawStoreU64 dst w0
  rawStoreU64 (dst + 8) w1
  rawStoreU64 (dst + 16) w2
  rawStoreU64 (dst + 24) w3

/-- Address `x` is not one of the 32 bytes at `a`. -/
def Outside32 (x a : Ptr) : Prop := x < a ∨ a + 32 ≤ x

theorem copyKey_eq (dst src : Ptr) (s : SvmState) :
    copyKey dst src s = .ok ()
      ((((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).writeU64
        (dst + 16) (s.readU64 (src + 16))).writeU64 (dst + 24) (s.readU64 (src + 24))) := rfl

/-- When the 32 bytes at `dst` do not wrap past the end of memory: the key at `dst` becomes the key that was
at `src`, no byte outside those 32 changes, and nothing else of the state does. -/
theorem copyKey_ok {dst src : Ptr} {s s' : SvmState} {u : Unit} (hb : dst ≤ 0xFFFFFFFFFFFFFFDF)
    (h : copyKey dst src s = .ok u s') :
    key s' dst = key s src ∧ (∀ x, Outside32 x dst → s'.mem x = s.mem x) ∧ { s' with mem := s.mem } = s := by
  rw [copyKey_eq] at h; cases h
  have b0 : dst ≤ 0xFFFFFFFFFFFFFFF7 := by addr_omega
  have b1 : dst + 8 ≤ 0xFFFFFFFFFFFFFFF7 := by addr_omega
  have b2 : dst + 16 ≤ 0xFFFFFFFFFFFFFFF7 := by addr_omega
  have b3 : dst + 24 ≤ 0xFFFFFFFFFFFFFFF7 := by addr_omega
  have d01 : dst + 8 ≤ dst + 8 ∨ dst + 8 + 8 ≤ dst := by addr_omega
  have d02 : dst + 8 ≤ dst + 16 ∨ dst + 16 + 8 ≤ dst := by addr_omega
  have d03 : dst + 8 ≤ dst + 24 ∨ dst + 24 + 8 ≤ dst := by addr_omega
  have d12 : dst + 8 + 8 ≤ dst + 16 ∨ dst + 16 + 8 ≤ dst + 8 := by addr_omega
  have d13 : dst + 8 + 8 ≤ dst + 24 ∨ dst + 24 + 8 ≤ dst + 8 := by addr_omega
  have d23 : dst + 16 + 8 ≤ dst + 24 ∨ dst + 24 + 8 ≤ dst + 16 := by addr_omega
  have d10 : dst + 8 + 8 ≤ dst ∨ dst + 8 ≤ dst + 8 := by addr_omega
  have d20 : dst + 16 + 8 ≤ dst ∨ dst + 8 ≤ dst + 16 := by addr_omega
  have d30 : dst + 24 + 8 ≤ dst ∨ dst + 8 ≤ dst + 24 := by addr_omega
  have d21 : dst + 16 + 8 ≤ dst + 8 ∨ dst + 8 + 8 ≤ dst + 16 := by addr_omega
  have d31 : dst + 24 + 8 ≤ dst + 8 ∨ dst + 8 + 8 ≤ dst + 24 := by addr_omega
  have d32 : dst + 24 + 8 ≤ dst + 16 ∨ dst + 16 + 8 ≤ dst + 24 := by addr_omega
  refine ⟨?_, fun x hx => ?_, rfl⟩
  · unfold key
    simp only [Kit.readU64_writeU64_same,
      Kit.readU64_writeU64_disjoint _ _ _ _ d10 b1 b0, Kit.readU64_writeU64_disjoint _ _ _ _ d20 b2 b0,
      Kit.readU64_writeU64_disjoint _ _ _ _ d30 b3 b0, Kit.readU64_writeU64_disjoint _ _ _ _ d21 b2 b1,
      Kit.readU64_writeU64_disjoint _ _ _ _ d31 b3 b1, Kit.readU64_writeU64_disjoint _ _ _ _ d32 b3 b2]
  · unfold Outside32 at hx
    have o0 : x < dst ∨ dst + 8 ≤ x := by addr_omega
    have o1 : x < dst + 8 ∨ dst + 8 + 8 ≤ x := by addr_omega
    have o2 : x < dst + 16 ∨ dst + 16 + 8 ≤ x := by addr_omega
    have o3 : x < dst + 24 ∨ dst + 24 + 8 ≤ x := by addr_omega
    rw [Kit.mem_writeU64_outside _ _ _ _ b3 o3, Kit.mem_writeU64_outside _ _ _ _ b2 o2,
      Kit.mem_writeU64_outside _ _ _ _ b1 o1, Kit.mem_writeU64_outside _ _ _ _ b0 o0]

/-- A key reads the same after a step that changed only the 32 bytes at `dst`, when the key's 32 bytes are
apart from those and neither runs past the end of memory. -/
theorem key_congr {s s' : SvmState} {p dst : Ptr} (h : ∀ x, Outside32 x dst → s'.mem x = s.mem x)
    (hpd : p + 32 ≤ dst ∨ dst + 32 ≤ p) (hp : p ≤ 0xFFFFFFFFFFFFFFDF) (hd : dst ≤ 0xFFFFFFFFFFFFFFDF) :
    key s' p = key s p := by
  have w : ∀ o : UInt64, o ≤ 24 → s'.readU64 (p + o) = s.readU64 (p + o) := fun o ho =>
    readU64_congr fun k hk => h _ (by unfold Outside32; addr_omega)
  have w0 := w 0 (by decide); rw [UInt64.add_zero] at w0
  unfold key; rw [w0, w 8 (by decide), w 16 (by decide), w 24 (by decide)]

theorem copyKey_atomic (dst src : Ptr) : Atomic (copyKey dst src) :=
  Atomic.of_eq_ok fun s => ⟨_, _, copyKey_eq dst src s⟩

end Kit
