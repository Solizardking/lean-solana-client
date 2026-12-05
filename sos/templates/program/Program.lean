import Kit

/-!
# A counter, proven

Accounts: 0 the counter (writable, owned by this program, 8 bytes of data: the count);
          1 anyone, who must sign.
Instruction data: a u64 amount, little-endian: add it to the count. Refused if the sum does not fit in 64 bits.

Built from Kit's checks (`requireSigner`, `requireWritable`, `requireOwner`) and its overflow-checked addition, so
the proof below is a few lines of their theorems.
-/

namespace Program

open LeanSVM Kit

@[inline] def add (counter user : AccountView) (progId : Ptr) (amt : UInt64) : SolanaM Unit := do
  requireSigner user
  requireWritable counter
  requireOwner counter progId Err.illegalOwner
  let len ← AccountView.dataLen counter
  SolanaM.require (len == 8) Err.invalidAccountData
  let n ← AccountView.readDataU64 counter 0
  let m ← checkedAdd64 n amt
  AccountView.writeDataU64 counter 0 m

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (counter, user, ix, progId) ← Input.parseStrict2 input
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let amt ← loadU64 ix.ptr 0
  add counter user progId amt

/-! ## Proof

`count s c` is the counter's stored count in state `s`. When `add` succeeds: the user signed, the counter is this
program's, the count grew by exactly `amt` (no wrap-around), and no other byte of memory changed. The one
assumption is where the loader put the counter: its data word does not wrap past the end of memory. -/

def count (s : SvmState) (counter : AccountView) : UInt64 := s.readU64 (counter + 88)

theorem add_ok {counter user : AccountView} {progId : Ptr} {amt : UInt64} {s s' : SvmState} {u : Unit}
    (hd : counter + 88 ≤ 0xFFFFFFFFFFFFFFF7) (h : add counter user progId amt s = .ok u s') :
    s.readU8 (user + 1) ≠ 0 ∧ key s (counter + 40) = key s progId ∧
    (count s' counter).toNat = (count s counter).toNat + amt.toNat ∧
    (∀ x, Outside x (counter + 88) → s'.mem x = s.mem x) ∧ { s' with mem := s.mem } = s := by
  unfold add at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨m, s1, h1, h⟩ := bind_ok h; obtain ⟨hm, _, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  have e : counter + (ABI.accDataOffset + 0) = counter + 88 := rfl
  simp only [AccountView.writeDataU64, rawStoreU64, e] at h hm
  cases h
  refine ⟨hsig, hown, ?_, fun x hx => mem_writeU64_outside s _ x m hd hx, rfl⟩
  unfold count; rw [readU64_writeU64_same]; exact hm

end Program
