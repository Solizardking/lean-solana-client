/-
# WireShims — specification shims for the `prog/` wire codecs (L9, L10, L13)

Companion to `proofs/INVARIANT-LEDGER.md`.

## Why shims, and what the gap is

`prog/quic/proto.lean` (`varLen`/`putVar`/`getVar`/`decodePn`) and
`prog/solana/vote.lean` (`wrShortVec`) are written in the client's
workspace-memory style: `partial def`s over raw byte offsets in a
caller-supplied workspace (`w : UInt64`), built on `lsc` intrinsics
(`load8`, `store8`, `bswap64`, …). They are **not part of any lake
library** and cannot be imported from standard Lean. Following the
scoping note in `aristotle/lean-client_spec.md`, each codec is
restated here as a pure function on `Nat` — a *specification shim* —
and the properties are proved of the shim.

The shim-vs-source gap, stated once and precisely:

* The shim models the *value* a codec writes/reads (the tagged integer
  for varints, the candidate packet number, the byte list for
  shortvec), not the byte layout in memory. For varints, `putVar`
  stores the tagged value big-endian in `varLen v` bytes and `getVar`
  reads it back and masks off the tag bits; the shim proves the
  value-level roundtrip and canonicity, and the byte-split/reassembly
  step itself is *not* modelled.
* `UInt64` wraparound is modelled only where it matters: every theorem
  states the range hypothesis (`v < 2^62`, etc.) under which the
  `Nat` and `UInt64` computations agree.
* `wrShortVec` is `partial` in the source; the shim's fuel-based
  writer is total, with fuel `v + 1` provably more than the recursion
  depth. Termination of the source `partial def` on all inputs is
  therefore *not* proved — it is part of the gap.

Source-level L9/L10/L13 therefore remain **OPEN** in the ledger; what
is PROVED is the shim, and the counterexamples below are shim-level
statements about the exact arithmetic the source performs.
-/

namespace WireShims

/-! ## 1. QUIC variable-length integers (RFC 9000 §16) — shim of
    `Q.varLen` (proto.lean:13), `Q.putVar` (proto.lean:15),
    `Q.getVar` (proto.lean:24)

Source, restated: the length is 1/2/4/8 by the thresholds
64 / 16384 / 2^30; the writer ORs the tag `0x00/0x4000/0x80000000/
0xC000000000000000` into the value (disjoint bits exactly when
`v < 2^62`, where OR = +); the reader masks with
`0x3f / 0x3fff / 0x3fffffff / 0x3fffffffffffffff`, i.e. takes the
value modulo the capacity `2^(8·len − 2)`. -/

/-- Shim of `Q.varLen`. -/
def varLen (v : Nat) : Nat :=
  if v < 64 then 1 else if v < 16384 then 2 else if v < 1073741824 then 4 else 8

/-- The capacity of a varint length: values `< capOf len` are exactly
    what a `len`-byte varint can carry. -/
def capOf (len : Nat) : Nat :=
  match len with
  | 1 => 64
  | 2 => 16384
  | 4 => 1073741824
  | _ => 4611686018427387904

/-- Shim of the tagged value `putVar` stores (tag OR value, written as
    + — equal to OR exactly on the disjoint-bit range `v < 2^62`). -/
def encVal (v : Nat) : Nat :=
  if v < 64 then v
  else if v < 16384 then v + 16384
  else if v < 1073741824 then v + 2147483648
  else v + 13835058055282163712

/-- Shim of `getVar`'s masking step, at the length the tag selects. -/
def decVal (len tagged : Nat) : Nat := tagged % capOf len

/-- The tag bits the reader recovers from the first byte select exactly
    `varLen v`: the quotient of the tagged value by the capacity is
    0, 1, 2, 3 in the four ranges (this is `Q.vlen`'s
    `1 <<< (firstByte >>> 6)` at the value level). -/
theorem varint_tag (v : Nat) (hv : v < 4611686018427387904) :
    encVal v / capOf (varLen v)
      = (if v < 64 then 0 else if v < 16384 then 1
         else if v < 1073741824 then 2 else 3) := by
  by_cases h1 : v < 64
  · simp [varLen, encVal, capOf, h1, Nat.div_eq_of_lt h1]
  by_cases h2 : v < 16384
  · simp only [varLen, encVal, capOf, if_neg h1, if_pos h2]
    omega
  by_cases h3 : v < 1073741824
  · simp only [varLen, encVal, capOf, if_neg h1, if_neg h2, if_pos h3]
    omega
  · simp only [varLen, encVal, capOf, if_neg h1, if_neg h2, if_neg h3]
    omega

/-- **Roundtrip (L9, shim)**: for every `v < 2^62`,
    decode ∘ encode is the identity. -/
theorem varint_roundtrip (v : Nat) (hv : v < 4611686018427387904) :
    decVal (varLen v) (encVal v) = v := by
  by_cases h1 : v < 64
  · simp [varLen, encVal, decVal, capOf, h1, Nat.mod_eq_of_lt h1]
  by_cases h2 : v < 16384
  · simp only [varLen, encVal, decVal, capOf, if_neg h1, if_pos h2,
      Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  by_cases h3 : v < 1073741824
  · simp only [varLen, encVal, decVal, capOf, if_neg h1, if_neg h2, if_pos h3]
    have htag : (2147483648 : Nat) = 1073741824 * 2 := rfl
    rw [htag, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
  · simp only [varLen, encVal, decVal, capOf, if_neg h1, if_neg h2, if_neg h3]
    have htag : (13835058055282163712 : Nat) = 4611686018427387904 * 3 := rfl
    rw [htag, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

/-- **Canonicity (L9, shim), fit half**: the chosen length's capacity
    strictly exceeds the value (for `v < 2^62`). -/
theorem varLen_fits (v : Nat) (hv : v < 4611686018427387904) :
    v < capOf (varLen v) := by
  by_cases h1 : v < 64
  · simp [varLen, capOf, h1]
  by_cases h2 : v < 16384
  · simp [varLen, capOf, h1, h2]
  by_cases h3 : v < 1073741824
  · simp [varLen, capOf, h1, h2, h3]
  · simp [varLen, capOf, h1, h2, h3, hv]

/-- **Canonicity (L9, shim), minimality half**: no shorter admissible
    length's capacity fits the value — `varLen` is the *least* length
    in {1,2,4,8} that can carry `v`. Together with `varLen_fits`, the
    encoding is the unique shortest (canonical) form. -/
theorem varLen_minimal (v len : Nat)
    (hlen : len = 1 ∨ len = 2 ∨ len = 4 ∨ len = 8)
    (hfit : v < capOf len) : varLen v ≤ len := by
  rcases hlen with rfl | rfl | rfl | rfl
  · simp only [capOf] at hfit
    simp [varLen, hfit]
  · simp only [capOf] at hfit
    by_cases h1 : v < 64
    · simp [varLen, h1]
    · simp [varLen, h1, hfit]
  · simp only [capOf] at hfit
    by_cases h1 : v < 64
    · simp [varLen, h1]
    by_cases h2 : v < 16384
    · simp [varLen, h1, h2]
    · simp [varLen, h1, h2, hfit]
  · by_cases h1 : v < 64
    · simp [varLen, h1]
    by_cases h2 : v < 16384
    · simp [varLen, h1, h2]
    by_cases h3 : v < 1073741824
    · simp [varLen, h1, h2, h3]
    · simp [varLen, h1, h2, h3]

/-- **COUNTEREXAMPLE (shim, faithful to the source arithmetic):
    the roundtrip fails at `v = 2^62`.** `putVar`'s 8-byte branch
    stores `v ||| 0xC000000000000000`; bit 62 of `v` collides with the
    tag, and `getVar`'s mask `&&& 0x3fffffffffffffff` returns
    `v % 2^62 = 0`. RFC 9000 caps varints at 2^62−1, so this is out of
    spec — but nothing in `putVar`/`varLen` checks or states the cap:
    a caller passing `v ≥ 2^62` silently encodes a different value.
    (In the shim's `+` form the stored integer differs from the
    source's OR form in the overlap case, but both mask to 0 — the
    decoded value, which is what the counterexample is about, agrees.) -/
theorem counterexample_varint_at_2_pow_62 :
    decVal (varLen 4611686018427387904) (encVal 4611686018427387904) = 0
      ∧ (4611686018427387904 : Nat) ≠ 0 := by
  decide

/-- **COUNTEREXAMPLE (shim): `putVar2` silently corrupts
    `v ≥ 16384`.** `Q.putVar2` (proto.lean:21) is documented "for
    length fields patched later" and unconditionally writes the
    2-byte form `put16 p (v ||| 0x4000)`. For `v = 16384` the value's
    own bit 14 *is* the tag bit: the stored 16 bits are `0x4000`, and
    `getVar` reads back 0. The shim models `put16` as truncation to
    16 bits followed by the reader's mask; both the OR form and the
    shim's `+` form decode to 0 here. -/
def enc2 (v : Nat) : Nat := (v + 16384) % 65536

def dec2 (t : Nat) : Nat := t % 16384

theorem counterexample_putVar2 :
    dec2 (enc2 16384) = 0 ∧ dec2 (enc2 16384) ≠ 16384 := by decide

/-! ## 2. Packet-number decode (RFC 9000 App. A) — shim of
    `Q.decodePn` (proto.lean:93)

Source, restated arithmetically: with `expected = largest + 1`,
`win = 1 <<< (pnLen * 8)`, `hwin = win / 2`, the candidate is
`(expected &&& ~~~(win − 1)) ||| trunc`. The shim writes that as
`expected − expected % win + trunc`, which is the same number exactly
when `trunc < win` (the truncated packet number fits the window —
true of every value `unprotect` can produce, since it reads exactly
`pnLen` bytes). The two adjustment branches and their guards are
copied verbatim. In the shim the window `w` is a parameter; the
source's `win = 2^(8·pnLen)` is always a power of two ≥ 2, hence
even — the theorems assume `0 < w` and, for the window property,
`w / 2 * 2 = w`. -/

/-- The candidate packet number, arithmetic form. -/
def candOf (expected trunc w : Nat) : Nat := expected - expected % w + trunc

/-- Shim of `Q.decodePn` (with `largest + 1` inlined as in the source). -/
def decodePn (largest trunc w : Nat) : Nat :=
  if candOf (largest + 1) trunc w + w / 2 ≤ largest + 1
      ∧ candOf (largest + 1) trunc w < 4611686018427387904 - w then
    candOf (largest + 1) trunc w + w
  else if candOf (largest + 1) trunc w > largest + 1 + w / 2
      ∧ candOf (largest + 1) trunc w ≥ w then
    candOf (largest + 1) trunc w - w
  else
    candOf (largest + 1) trunc w

/-- The candidate is congruent to `trunc` modulo the window. -/
theorem candOf_mod (e trunc w : Nat) (hw : 0 < w) (ht : trunc < w) :
    candOf e trunc w % w = trunc := by
  have hdm := Nat.div_add_mod e w
  have hsub : e - e % w = w * (e / w) := by omega
  unfold candOf
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-- The candidate lies within one window of `expected`. -/
theorem candOf_bounds (e trunc w : Nat) (hw : 0 < w) (ht : trunc < w) :
    candOf e trunc w < e + w ∧ e < candOf e trunc w + w := by
  have hmod : e % w < w := Nat.mod_lt e hw
  unfold candOf
  constructor <;> omega

/-- **Congruence (L10, shim)**: the decoded packet number is always
    congruent to the truncated value modulo the window — the property
    that makes it *a* valid completion of the truncated number. -/
theorem decodePn_mod (largest trunc w : Nat) (hw : 0 < w) (ht : trunc < w) :
    decodePn largest trunc w % w = trunc := by
  have hc := candOf_mod (largest + 1) trunc w hw ht
  unfold decodePn
  by_cases hb1 : candOf (largest + 1) trunc w + w / 2 ≤ largest + 1
      ∧ candOf (largest + 1) trunc w < 4611686018427387904 - w
  · rw [if_pos hb1, Nat.add_mod_right, hc]
  · rw [if_neg hb1]
    by_cases hb2 : candOf (largest + 1) trunc w > largest + 1 + w / 2
        ∧ candOf (largest + 1) trunc w ≥ w
    · rw [if_pos hb2]
      calc (candOf (largest + 1) trunc w - w) % w
          = (candOf (largest + 1) trunc w - w + w) % w := by
            rw [Nat.add_mod_right]
        _ = candOf (largest + 1) trunc w % w := by
            rw [Nat.sub_add_cancel hb2.2]
        _ = trunc := hc
    · rw [if_neg hb2, hc]

/-- **Window property (L10, shim)**: under the stated side conditions,
    the decoded number is within half a window of `expected`:
    `expected ≤ result + hwin` and `result ≤ expected + hwin`.
    The side conditions are load-bearing, not boilerplate:
    `h62` keeps the source's `cand < 2^62 − win` guard from blocking
    the upward adjustment, and `hbig` keeps the `cand ≥ win` guard
    from blocking the downward one — see the counterexample below. -/
theorem decodePn_window (largest trunc w : Nat) (hw : 0 < w)
    (heven : w / 2 * 2 = w) (ht : trunc < w)
    (h62 : largest + 1 + 2 * w ≤ 4611686018427387904)
    (hbig : w ≤ largest + 1 + w / 2) :
    largest + 1 ≤ decodePn largest trunc w + w / 2
      ∧ decodePn largest trunc w ≤ largest + 1 + w / 2 := by
  have hc := candOf_bounds (largest + 1) trunc w hw ht
  unfold decodePn
  by_cases hb1 : candOf (largest + 1) trunc w + w / 2 ≤ largest + 1
      ∧ candOf (largest + 1) trunc w < 4611686018427387904 - w
  · rw [if_pos hb1]
    constructor <;> omega
  · rw [if_neg hb1]
    have hguard : candOf (largest + 1) trunc w < 4611686018427387904 - w := by
      omega
    have hnotlow : ¬ candOf (largest + 1) trunc w + w / 2 ≤ largest + 1 := by
      intro hle
      exact hb1 ⟨hle, hguard⟩
    by_cases hb2 : candOf (largest + 1) trunc w > largest + 1 + w / 2
        ∧ candOf (largest + 1) trunc w ≥ w
    · rw [if_pos hb2]
      constructor <;> omega
    · rw [if_neg hb2]
      have hnotboth : ¬ (candOf (largest + 1) trunc w > largest + 1 + w / 2
          ∧ candOf (largest + 1) trunc w ≥ w) := hb2
      constructor <;> omega

/-- **COUNTEREXAMPLE (shim): the window property fails
    unconditionally.** With `largest = 9` (expected 10), window 256
    and `trunc = 200`: the candidate 200 is more than half a window
    above expected, but the downward adjustment is guarded by
    `cand ≥ win` (200 < 256), so `decodePn` returns 200 — 190 away
    from expected, well outside the ±128 window. This is faithful to
    RFC 9000 App. A (the algorithm assumes the largest received
    number is already in the right window epoch); the counterexample
    records that the ±hwin property is *conditional*, and names the
    exact guard that makes it so. -/
theorem counterexample_decodePn_window_edge :
    decodePn 9 200 256 = 200 ∧ 200 > (9 + 1) + 256 / 2 := by decide

/-! ## 3. Shortvec / LEB128 (Solana compact-u16) — shim of
    `SolVote.wrShortVec` (vote.lean:39–41)

Source: `partial def wrShortVec (p v) := if v < 128 then w8 p v else
wrShortVec (w8 p ((v &&& 0x7f) ||| 0x80)) (v >>> 7)` — emit the low 7
bits with the continuation bit set, recurse on `v >>> 7`. The shim's
writer is the same recursion made structural with fuel; the reader
`svDec` is the standard LEB128 reader (the client stack contains **no**
shortvec decoder at all — `grep` over `prog/solana/` finds writers
only — so the reader is part of the shim, and L13's "decoder the
client uses" has no source referent; see the ledger). -/

/-- Fuel-based shim of `wrShortVec`: byte list emitted, in order. -/
def svEncF : Nat → Nat → List Nat
  | 0, v => [v % 128]
  | fuel + 1, v =>
      if v < 128 then [v] else (v % 128 + 128) :: svEncF fuel (v / 128)

/-- The shim writer with fuel `v + 1` (provably ample: each step
    divides by 128, so the depth is at most `v`'s digit count). -/
def svEnc (v : Nat) : List Nat := svEncF (v + 1) v

/-- The standard LEB128 reader (shim only — no source counterpart). -/
def svDec : List Nat → Option Nat
  | [] => none
  | b :: rest =>
      if b < 128 then some b
      else (svDec rest).map (fun x => (b - 128) + 128 * x)

/-- Fuel is ample: any `v` is below `128^(v+1)`. -/
theorem lt_pow_succ (v : Nat) : v < 128 ^ (v + 1) := by
  induction v with
  | zero => decide
  | succ k ih =>
    have h1 : 128 ^ (k + 2) = 128 * 128 ^ (k + 1) := by
      rw [Nat.pow_succ']
    omega

/-- **Roundtrip (L13, shim)**: with enough fuel, the standard reader
    inverts the writer exactly, for every value. -/
theorem svDec_svEncF : ∀ fuel v, v < 128 ^ fuel → svDec (svEncF fuel v) = some v := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv
    have hv1 : v < 1 := hv
    have : v = 0 := by omega
    subst this
    rfl
  | succ fuel ih =>
    intro v hv
    by_cases h : v < 128
    · simp [svEncF, svDec, h]
    · have hv' : v / 128 < 128 ^ fuel := by
        have h2 : (128 : Nat) ^ (fuel + 1) = 128 ^ fuel * 128 := by
          rw [Nat.pow_succ]
        rw [h2] at hv
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr hv
      have ihv := ih (v / 128) hv'
      simp only [svEncF, if_neg (show ¬ v < 128 from h), svDec,
        if_neg (show ¬ v % 128 + 128 < 128 by omega), ihv, Option.map_some,
        Option.some.injEq]
      omega

/-- **Roundtrip for the fuel-`v+1` writer (L13, shim).** -/
theorem svEnc_roundtrip (v : Nat) : svDec (svEnc v) = some v :=
  svDec_svEncF (v + 1) v (lt_pow_succ v)

/-- **Canonical form (L13, shim)**: every encoding decomposes as
    `prefix ++ [last]` with every prefix byte ≥ 128 (continuation bit
    set) and the final byte < 128 (continuation bit clear). The writer
    never emits an overlong/trailing-zero form. -/
theorem svEncF_canonical : ∀ fuel v, v < 128 ^ fuel →
    ∃ bs last, svEncF fuel v = bs ++ [last] ∧ last < 128
      ∧ ∀ b ∈ bs, 128 ≤ b := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv
    have hv1 : v < 1 := hv
    have : v = 0 := by omega
    subst this
    exact ⟨[], 0, rfl, by decide, fun b hb => by simp at hb⟩
  | succ fuel ih =>
    intro v hv
    by_cases h : v < 128
    · exact ⟨[], v, by simp [svEncF, h], h, fun b hb => by simp at hb⟩
    · have hv' : v / 128 < 128 ^ fuel := by
        have h2 : (128 : Nat) ^ (fuel + 1) = 128 ^ fuel * 128 := by
          rw [Nat.pow_succ]
        rw [h2] at hv
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr hv
      obtain ⟨bs, last, hEq, hLast, hBs⟩ := ih (v / 128) hv'
      refine ⟨(v % 128 + 128) :: bs, last, ?_, hLast, ?_⟩
      · simp only [svEncF, if_neg (show ¬ v < 128 from h), hEq]
        rfl
      · intro b hb
        cases hb with
        | head => omega
        | tail _ hb' => exact hBs b hb'

/-- **COUNTEREXAMPLE (shim): the writer is not a compact-u16 writer
    for arbitrary inputs.** Solana's shortvec is compact-*u16*: a
    canonical encoding is at most 3 bytes. `wrShortVec` imposes no
    bound at all — the shim of its recursion on `128^3` emits 4 bytes
    `[128, 128, 128, 1]`. In `voteTx` the encoded value is
    `dlen = 46 + 12·n + …`, so a lockout count `n ≥ 1366` would push
    the length past the compact-u16 range the receiving program's
    decoder expects. (Whether real vote states can carry that many
    lockouts is a protocol question; the *writer* checks nothing.) -/
theorem counterexample_svEnc_four_bytes :
    svEnc (128 ^ 3) = [128, 128, 128, 1] ∧ (svEnc (128 ^ 3)).length = 4 := by
  decide

/-- **COUNTEREXAMPLE (shim reader): overlong forms decode fine.**
    The standard LEB128 reader accepts `[133, 0]` — the value 5 with
    a trailing zero group — and returns 5, exactly what the canonical
    `[5]` returns. So even where a reader exists, "no overlong forms
    accepted" is a property a decoder must *add* (Solana's does, by
    the u16 bound); it does not come from LEB128 itself. Recorded
    because spec L13 phrases canonicity as a decoder property, while
    this client ships no decoder in which it could live. -/
theorem counterexample_svDec_overlong :
    svDec [133, 0] = some 5 ∧ svDec [5] = some 5 := by decide

end WireShims
