import Spec.Halts

/-!
# Lemmas for proofs that a build refines its source

lean-svm's account walk as a value (`nextAcc`, `skipV`, with `skipAccounts_eq'`), and the facts about bytes
and sums that symbolic runs of the two sides need to meet.
-/

namespace Spec
open LeanSVM

/-- The account after the one at `c` (lean-svm's `nextCursor`), as a value. -/
def nextAcc (s : SvmState) (c : Ptr) : Ptr :=
  if s.readU8 c = 0xFF then ((s.readU64 (c + 80) + 10343) &&& 0xFFFFFFFFFFFFFFF8) + c else c + 8

/-- `skipAccounts`, as a value. -/
def skipV (s : SvmState) (c : Ptr) : Nat → Ptr
  | 0 => c
  | n + 1 => skipV s (nextAcc s c) n

theorem u8_toUInt64_eq (x : UInt8) (k : Nat) (hk : k < 256) : x.toUInt64 = UInt64.ofNat k ↔ x = UInt8.ofNat k := by
  constructor
  · intro h
    apply UInt8.toNat_inj.mp
    have := congrArg UInt64.toNat h
    simp at this
    simp; omega
  · intro h; subst h; apply UInt64.toNat_inj.mp; simp; omega

@[simp] theorem toU64_eq_zero (x : UInt8) : x.toUInt64 = 0 ↔ x = 0 := by
  constructor <;> intro h
  · apply UInt8.toNat_inj.mp; have := congrArg UInt64.toNat h; simpa using this
  · subst h; rfl

@[simp] theorem toU64_eq_one (x : UInt8) : x.toUInt64 = 1 ↔ x = 1 := by
  have := u8_toUInt64_eq x 1 (by decide); simpa using this
@[simp] theorem toU64_eq_two (x : UInt8) : x.toUInt64 = 2 ↔ x = 2 := by
  have := u8_toUInt64_eq x 2 (by decide); simpa using this
@[simp] theorem toU64_eq_three (x : UInt8) : x.toUInt64 = 3 ↔ x = 3 := by
  have := u8_toUInt64_eq x 3 (by decide); simpa using this

@[simp] theorem toU64_eq_255 (x : UInt8) : x.toUInt64 = 255 ↔ x = 255 := by
  have := u8_toUInt64_eq x 255 (by decide); simpa using this

@[simp] theorem one_le_iff_ne_zero (x : UInt64) : 1 ≤ x ↔ x ≠ 0 := by
  rw [UInt64.le_iff_toNat_le]; constructor
  · intro h e; subst e; simp at h
  · intro h; have : x.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e)); simp; omega

theorem nextCursor_eq (s : SvmState) (c : Ptr) : AccountView.nextCursor c s = .ok (nextAcc s c) s := by
  unfold AccountView.nextCursor nextAcc
  by_cases h : s.readU8 c = 0xFF <;> simp [h, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU8, rawLoadU64,
    ABI.nonDupMarker, ABI.accDataLenOffset, ABI.accStrideRoundAdd, ABI.align8Mask, UInt64.add_comm]

theorem skipAccounts_eq (s : SvmState) : ∀ (n : Nat) (c r : UInt64), r.toNat = n →
    Input.skipAccounts c r s = .ok (skipV s c n) s := by
  intro n
  induction n with
  | zero =>
    intro c r hr
    have : r = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    subst this; rw [Input.skipAccounts]; simp [skipV, Pure.pure, SolanaM.pure]
  | succ n ih =>
    intro c r hr
    have hne : r ≠ 0 := by intro h; subst h; simp at hr
    rw [Input.skipAccounts]
    simp only [hne, dite_false, Bind.bind, SolanaM.bind, nextCursor_eq, skipV]
    apply ih
    rw [UInt64.toNat_sub_of_le]
    · simp; omega
    · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)


theorem skipAccounts_eq' (s : SvmState) (c r : UInt64) : Input.skipAccounts c r s = .ok (skipV s c r.toNat) s :=
  skipAccounts_eq s _ c r rfl

theorem fold_lits (n m : Nat) (x : UInt64) :
    (no_index (OfNat.ofNat n : UInt64)) + ((no_index (OfNat.ofNat m : UInt64)) + x) =
      ((OfNat.ofNat n : UInt64) + OfNat.ofNat m) + x := (UInt64.add_assoc _ _ _).symm

/-! Writing memory changes nothing else of the state. -/
@[simp] theorem writeU8_stackSp (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).stackSp = s.stackSp := rfl
@[simp] theorem writeU32_stackSp (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).stackSp = s.stackSp := rfl
@[simp] theorem writeU64_stackSp (s : SvmState) (a v : UInt64) : (s.writeU64 a v).stackSp = s.stackSp := rfl
@[simp] theorem writeBytes_stackSp (s : SvmState) (a : UInt64) (bs : List UInt8) : (s.writeBytes a bs).stackSp = s.stackSp := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes, ih]; rfl
@[simp] theorem writeU8_slot (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).slot = s.slot := rfl
@[simp] theorem writeU32_slot (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).slot = s.slot := rfl
@[simp] theorem writeU64_slot (s : SvmState) (a v : UInt64) : (s.writeU64 a v).slot = s.slot := rfl
@[simp] theorem writeBytes_slot (s : SvmState) (a : UInt64) (bs : List UInt8) : (s.writeBytes a bs).slot = s.slot := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes, ih]; rfl
@[simp] theorem writeU8_epochStartTimestamp (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).epochStartTimestamp = s.epochStartTimestamp := rfl
@[simp] theorem writeU32_epochStartTimestamp (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).epochStartTimestamp = s.epochStartTimestamp := rfl
@[simp] theorem writeU64_epochStartTimestamp (s : SvmState) (a v : UInt64) : (s.writeU64 a v).epochStartTimestamp = s.epochStartTimestamp := rfl
@[simp] theorem writeBytes_epochStartTimestamp (s : SvmState) (a : UInt64) (bs : List UInt8) : (s.writeBytes a bs).epochStartTimestamp = s.epochStartTimestamp := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes, ih]; rfl
@[simp] theorem writeU8_epoch (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).epoch = s.epoch := rfl
@[simp] theorem writeU32_epoch (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).epoch = s.epoch := rfl
@[simp] theorem writeU64_epoch (s : SvmState) (a v : UInt64) : (s.writeU64 a v).epoch = s.epoch := rfl
@[simp] theorem writeBytes_epoch (s : SvmState) (a : UInt64) (bs : List UInt8) : (s.writeBytes a bs).epoch = s.epoch := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes, ih]; rfl
@[simp] theorem writeU8_leaderScheduleEpoch (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).leaderScheduleEpoch = s.leaderScheduleEpoch := rfl
@[simp] theorem writeU32_leaderScheduleEpoch (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).leaderScheduleEpoch = s.leaderScheduleEpoch := rfl
@[simp] theorem writeU64_leaderScheduleEpoch (s : SvmState) (a v : UInt64) : (s.writeU64 a v).leaderScheduleEpoch = s.leaderScheduleEpoch := rfl
@[simp] theorem writeBytes_leaderScheduleEpoch (s : SvmState) (a : UInt64) (bs : List UInt8) : (s.writeBytes a bs).leaderScheduleEpoch = s.leaderScheduleEpoch := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes, ih]; rfl
@[simp] theorem writeU8_unixTimestamp (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).unixTimestamp = s.unixTimestamp := rfl
@[simp] theorem writeU32_unixTimestamp (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).unixTimestamp = s.unixTimestamp := rfl
@[simp] theorem writeU64_unixTimestamp (s : SvmState) (a v : UInt64) : (s.writeU64 a v).unixTimestamp = s.unixTimestamp := rfl
@[simp] theorem writeBytes_unixTimestamp (s : SvmState) (a : UInt64) (bs : List UInt8) : (s.writeBytes a bs).unixTimestamp = s.unixTimestamp := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes, ih]; rfl
@[simp] theorem writeU8_cpiHandler (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).cpiHandler = s.cpiHandler := rfl
@[simp] theorem writeU32_cpiHandler (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).cpiHandler = s.cpiHandler := rfl
@[simp] theorem writeU64_cpiHandler (s : SvmState) (a v : UInt64) : (s.writeU64 a v).cpiHandler = s.cpiHandler := rfl
@[simp] theorem writeBytes_cpiHandler (s : SvmState) (a : UInt64) (bs : List UInt8) : (s.writeBytes a bs).cpiHandler = s.cpiHandler := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes, ih]; rfl
@[simp] theorem writeU8_logs (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).logs = s.logs := rfl
@[simp] theorem writeU32_logs (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).logs = s.logs := rfl
@[simp] theorem writeU64_logs (s : SvmState) (a v : UInt64) : (s.writeU64 a v).logs = s.logs := rfl
@[simp] theorem writeBytes_logs (s : SvmState) (a : UInt64) (bs : List UInt8) : (s.writeBytes a bs).logs = s.logs := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes, ih]; rfl

/-! Memory alone: every read and write as a function of `mem`, so states that differ only in what a run does
not compare (the source's stack pointer) give the same terms. -/

namespace M
def w8 (m : UInt64 → UInt8) (a : UInt64) (v : UInt8) : UInt64 → UInt8 := fun x => if x == a then v else m x
def w16 (m : UInt64 → UInt8) (a : UInt64) (v : UInt16) : UInt64 → UInt8 :=
  w8 (w8 m a v.toUInt8) (a + 1) (v >>> 8).toUInt8
def w32 (m : UInt64 → UInt8) (a : UInt64) (v : UInt32) : UInt64 → UInt8 :=
  w16 (w16 m a v.toUInt16) (a + 2) (v >>> 16).toUInt16
def w64 (m : UInt64 → UInt8) (a : UInt64) (v : UInt64) : UInt64 → UInt8 :=
  w32 (w32 m a v.toUInt32) (a + 4) (v >>> 32).toUInt32
def wbytes (m : UInt64 → UInt8) (a : UInt64) : List UInt8 → UInt64 → UInt8
  | [] => m
  | b :: bs => wbytes (w8 m a b) (a + 1) bs
def r16 (m : UInt64 → UInt8) (a : UInt64) : UInt16 := (m a).toUInt16 ||| ((m (a + 1)).toUInt16 <<< 8)
def r32 (m : UInt64 → UInt8) (a : UInt64) : UInt32 :=
  (m a).toUInt32 ||| ((m (a + 1)).toUInt32 <<< 8) ||| ((m (a + 2)).toUInt32 <<< 16) ||| ((m (a + 3)).toUInt32 <<< 24)
def r64 (m : UInt64 → UInt8) (a : UInt64) : UInt64 := (r32 m a).toUInt64 ||| ((r32 m (a + 4)).toUInt64 <<< 32)
def rbytes (m : UInt64 → UInt8) (a : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 => m a :: rbytes m (a + 1) k
def slice (m : UInt64 → UInt8) (p : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 => rbytes m (r64 m p) (r64 m (p + 8)).toNat ++ slice m (p + 16) k
end M

theorem writeU8_mem (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).mem = M.w8 s.mem a v := rfl
theorem writeU16_mem (s : SvmState) (a : UInt64) (v : UInt16) : (s.writeU16 a v).mem = M.w16 s.mem a v := rfl
theorem writeU32_mem (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).mem = M.w32 s.mem a v := rfl
theorem writeU64_mem (s : SvmState) (a v : UInt64) : (s.writeU64 a v).mem = M.w64 s.mem a v := rfl
theorem writeBytes_mem (s : SvmState) (a : UInt64) (bs : List UInt8) :
    (s.writeBytes a bs).mem = M.wbytes s.mem a bs := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes, M.wbytes, ih, writeU8_mem]
theorem readU8_mem (s : SvmState) (a : UInt64) : s.readU8 a = s.mem a := rfl
theorem readU16_mem (s : SvmState) (a : UInt64) : s.readU16 a = M.r16 s.mem a := rfl
theorem readU32_mem (s : SvmState) (a : UInt64) : s.readU32 a = M.r32 s.mem a := rfl
theorem readU64_mem (s : SvmState) (a : UInt64) : s.readU64 a = M.r64 s.mem a := rfl
theorem readBytes_mem (s : SvmState) (a : UInt64) (n : Nat) : s.readBytes a n = M.rbytes s.mem a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [SvmState.readBytes, M.rbytes, ih, readU8_mem]
theorem readSliceVec_mem (s : SvmState) (p : UInt64) (n : Nat) : s.readSliceVec p n = M.slice s.mem p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [SvmState.readSliceVec, M.slice, ih, readBytes_mem, readU64_mem]

/-! A run's steps as propositional rewrites. `SolanaM.bind` unfolds to a `match`, and `simp` reduces a `match` on
`.ok a s` without a proof, so the kernel then has to see that a program and the program a few steps on are the
same. It compares the two `match`es' continuations (with the state a variable) and the states at different points
of the run, and unfolds what it meets, such as `writeBytes` of `Sha256.hash` of symbolic bytes, which it cannot
finish. With `andThen` and these lemmas, and `simp (config := { implicitDefEqProofs := false })` so that they stay in
the proof, every step of the run is a rewrite whose two sides the kernel only matches. -/

/-- `SolanaM.bind`'s case split, as a function `simp` rewrites only with `andThen_ok` and `andThen_err`. -/
def andThen {α β : Type} (r : SvmStep α) (f : α → SolanaM β) : SvmStep β :=
  match r with | .ok a s => f a s | .err c s => .err c s
theorem bind_apply {α β : Type} (x : SolanaM α) (f : α → SolanaM β) (s : SvmState) :
    (x >>= f) s = andThen (x s) f := rfl
theorem solanaBind_apply {α β : Type} (x : SolanaM α) (f : α → SolanaM β) (s : SvmState) :
    SolanaM.bind x f s = andThen (x s) f := rfl
theorem andThen_ok {α β : Type} (a : α) (s : SvmState) (f : α → SolanaM β) : andThen (.ok a s) f = f a s := rfl
theorem andThen_err {α β : Type} (c : UInt64) (s : SvmState) (f : α → SolanaM β) :
    andThen (.err c s) f = .err c s := rfl

/-- simp rewrites only the step being run, never the rest of the program: a run is then evaluated in order, and a
path that fails early does not unfold the code it never reaches. -/
@[congr] theorem andThen_congr {α β : Type} {r r' : SvmStep α} (f : α → SolanaM β) (h : r = r') :
    andThen r f = andThen r' f := h ▸ rfl

/-! The register file kept small: a run's `set`s collapse and sort, so a long program reads registers through at
most eleven updates instead of one per instruction. (For proofs that step with these in place of `set`.) -/

theorem set_apply (r : Nat → UInt64) (d : Nat) (v : UInt64) (i : Nat) : set r d v i = if i = d then v else r i := by
  simp [set]

theorem set_set_same (r : Nat → UInt64) (d : Nat) (v w : UInt64) : set (set r d v) d w = set r d w := by
  funext i; simp [set]; split <;> rfl

theorem set_set_comm (r : Nat → UInt64) (a b : Nat) (v w : UInt64) (h : b < a) :
    set (set r a v) b w = set (set r b w) a v := by
  funext i; simp only [set]
  by_cases hb : i = b
  · subst hb; have : (i == a) = false := by simp; omega
    simp [this]
  · by_cases ha : i = a <;> simp_all

end Spec
