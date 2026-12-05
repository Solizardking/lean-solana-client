/-!
# Poc.Blockhash — blockhash injection, ported from Listen's `blockhash-cache`

A clean-room Lean specification of the one operation in Listen
(piotrostr/listen, crate `blockhash-cache`, `src/lib.rs`) that the Lean
Solana client actually needs:

* Rust: `inject_blockhash_into_encoded_tx(base64_tx, blockhash)` — decode a
  bincode `VersionedTransaction` / legacy `Transaction`, replace
  `message.recent_blockhash`, re-encode. Its own Rust test builds a legacy
  system-transfer transaction, injects the hash
  `CkqVVMoo6LUqzqKSQVFNL4Yxv3TXyTh1NQxTSG2Z9gTq`, and asserts the message's
  `recent_blockhash` field equals it afterwards.
* The cache half of that crate only ever hands out a hash it fetched via
  `getLatestBlockhash`; while unfetched it holds `Hash::default()` (32 zero
  bytes) and `get_blockhash` treats the zero hash as "not ready" and fetches
  instead of returning it. That guard is specified here as `usable`.

This file models a serialized legacy transaction as a `List UInt8` in the
exact layout our own builders emit (`prog/solana/tx.lean`, `vote.lean`):

```
[shortvec sig count][sig 64 × count][header 3][shortvec key count]
[key 32 × count][recent blockhash 32][instructions …]
```

(shortvec counts are modelled as single bytes, i.e. counts < 128 — true for
every transaction this client builds: 1–2 signatures, 3 keys.)

## PROVEN (kernel-checked, no placeholders)

* `injectAt_length` — injection preserves the transaction length.
* `injectAt_prefix` — every byte before the blockhash field is unchanged.
* `injectAt_segment` — the 32 bytes at the blockhash offset are exactly the
  injected hash.
* `injectAt_suffix` — every byte after the blockhash field is unchanged.
* `zero_not_usable` — the zero hash (Listen's `Hash::default()`) is never
  `usable`, so a spec-conforming cache can never inject it as "fresh".

## Checked by `decide` on concrete fixtures

* `bhOffset_transfer = 165` and `bhOffset_vote = 165` — the offset computed
  from the header bytes of the transfer / vote layouts (1 signature, 3 keys).
* `inject_transfer_example` — injecting `0x55…` into the transfer fixture
  yields exactly the fixture built with `0x55…` in the blockhash field and
  the original signature bytes untouched in the model (the runtime vectors
  in `tests/solana/blockhash_vectors.lean` check the real builders, where
  the signature *does* change because it covers the message — in the real
  builders the blockhash is written before signing, never after).

The runtime counterpart is `prog/solana/blockhash.lean`
(`SolBlockhash.inject`), exercised by `tests/run_blockhash.sh`.
-/

namespace Poc.Blockhash

/-- Replace the `h.length` bytes of `tx` starting at `off` with `h`.
    This is the whole of Listen's injection operation, stated on bytes. -/
def injectAt (tx : List UInt8) (off : Nat) (h : List UInt8) : List UInt8 :=
  tx.take off ++ h ++ tx.drop (off + h.length)

/-- Offset of the `recent_blockhash` field in a serialized legacy
    transaction, read from the transaction's own header bytes: one shortvec
    byte for the signature count, 64 bytes per signature, the 3-byte message
    header, one shortvec byte for the account-key count, 32 bytes per key. -/
def bhOffset (tx : List UInt8) : Nat :=
  let sc := (tx[0]?).map UInt8.toNat |>.getD 0
  let kc := (tx[1 + 64 * sc + 3]?).map UInt8.toNat |>.getD 0
  1 + 64 * sc + 3 + 1 + 32 * kc

/-- Listen's zero hash: `Hash::default()`, 32 zero bytes. -/
def zeroHash : List UInt8 := List.replicate 32 0

/-- A hash a cache may hand out: exactly 32 bytes and not the zero hash.
    Mirrors `BlockhashCache::get_blockhash`, which refuses to return the
    default hash and fetches instead. -/
def usable (h : List UInt8) : Prop :=
  h.length = 32 ∧ h ≠ zeroHash

theorem injectAt_length (tx : List UInt8) (off : Nat) (h : List UInt8)
    (hfit : off + h.length ≤ tx.length) :
    (injectAt tx off h).length = tx.length := by
  have hoff : off ≤ tx.length :=
    Nat.le_trans (Nat.le_add_right off h.length) hfit
  unfold injectAt
  rw [List.length_append, List.length_append, List.length_take, List.length_drop,
    Nat.min_eq_left hoff]
  omega

theorem injectAt_prefix (tx : List UInt8) (off : Nat) (h : List UInt8)
    (hoff : off ≤ tx.length) :
    (injectAt tx off h).take off = tx.take off := by
  have htake : (tx.take off).length = off := by
    rw [List.length_take, Nat.min_eq_left hoff]
  have hform : injectAt tx off h
      = tx.take off ++ (h ++ tx.drop (off + h.length)) := by
    simp [injectAt, List.append_assoc]
  rw [hform, List.take_append_of_le_length (Nat.le_of_eq htake.symm)]
  rw [List.take_of_length_le (Nat.le_of_eq htake)]

theorem injectAt_segment (tx : List UInt8) (off : Nat) (h : List UInt8)
    (hfit : off + h.length ≤ tx.length) :
    ((injectAt tx off h).drop off).take h.length = h := by
  have hoff : off ≤ tx.length :=
    Nat.le_trans (Nat.le_add_right off h.length) hfit
  have htake : (tx.take off).length = off := by
    rw [List.length_take, Nat.min_eq_left hoff]
  have hform : injectAt tx off h
      = tx.take off ++ (h ++ tx.drop (off + h.length)) := by
    simp [injectAt, List.append_assoc]
  rw [hform, List.drop_append_of_le_length (Nat.le_of_eq htake.symm),
    List.drop_of_length_le (Nat.le_of_eq htake), List.nil_append,
    List.take_append_of_le_length (Nat.le_refl h.length),
    List.take_of_length_le (Nat.le_refl h.length)]

theorem injectAt_suffix (tx : List UInt8) (off : Nat) (h : List UInt8)
    (hfit : off + h.length ≤ tx.length) :
    (injectAt tx off h).drop (off + h.length) = tx.drop (off + h.length) := by
  have hoff : off ≤ tx.length :=
    Nat.le_trans (Nat.le_add_right off h.length) hfit
  have htake : (tx.take off).length = off := by
    rw [List.length_take, Nat.min_eq_left hoff]
  have hform : injectAt tx off h
      = tx.take off ++ (h ++ tx.drop (off + h.length)) := by
    simp [injectAt, List.append_assoc]
  have hdropTake : List.drop (off + h.length) (tx.take off) = [] :=
    List.drop_of_length_le (by rw [htake]; exact Nat.le_add_right off h.length)
  have hdropH : List.drop h.length (h ++ tx.drop (off + h.length))
      = tx.drop (off + h.length) := by
    rw [List.drop_append, List.drop_of_length_le (Nat.le_refl h.length),
      show h.length - h.length = 0 by omega, List.drop_zero, List.nil_append]
  rw [hform, List.drop_append, htake, hdropTake, List.nil_append,
    show off + h.length - off = h.length by omega, hdropH]

theorem zero_not_usable : ¬ usable zeroHash := by
  intro hcon
  exact hcon.2 rfl

/-! ## Concrete fixtures (decide-checked)

The transfer fixture mirrors `SolTx.transfer` byte for byte in the message
region: signature count 1, a 64-byte signature, header (1, 0, 1), 3 keys
(payer `0x22…`, recipient `0x33…`, system program `0x00…`), blockhash, then
the instruction tail (count 1, program index 2, account indices [0, 1],
data length 12, u32 2 ‖ u64 lamports). The signature bytes are a stand-in
pattern — the model treats them as opaque, exactly as injection does. -/

/-- One repeated byte as a byte string of length `n`. -/
def rep (b : UInt8) (n : Nat) : List UInt8 := List.replicate n b

def transferTx (bh : List UInt8) : List UInt8 :=
  [1] ++ rep 0x11 64 ++ [1, 0, 1] ++ [3] ++
  rep 0x22 32 ++ rep 0x33 32 ++ rep 0x00 32 ++ bh ++
  [1, 2, 2, 0, 1, 12, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The vote fixture has the same header shape (1 signature, 3 keys:
    authority, vote account, vote program), so its blockhash sits at the
    same offset; only the instruction tail differs. -/
def voteTx (bh : List UInt8) : List UInt8 :=
  [1] ++ rep 0x11 64 ++ [1, 0, 1] ++ [3] ++
  rep 0x22 32 ++ rep 0x33 32 ++ rep 0x44 32 ++ bh ++
  [1, 2, 2, 1, 0, 1]

set_option maxRecDepth 8192

example : bhOffset (transferTx (rep 0x44 32)) = 165 := by decide

example : bhOffset (voteTx (rep 0x44 32)) = 165 := by decide

example : (transferTx (rep 0x44 32)).length = 215 := by decide

/-- The headline vector, mirroring Listen's Rust test: build with one
    blockhash, inject another, and the result is byte-for-byte the
    transaction built with the second blockhash. -/
example : injectAt (transferTx (rep 0x44 32)) 165 (rep 0x55 32)
    = transferTx (rep 0x55 32) := by decide

example : injectAt (voteTx (rep 0x44 32)) (bhOffset (voteTx (rep 0x44 32)))
      (rep 0x55 32)
    = voteTx (rep 0x55 32) := by decide

/-- A fetched (non-zero) 32-byte hash is usable; the zero hash is the only
    32-byte value the guard rejects by construction of `usable` — the
    rejection itself is `zero_not_usable` above. -/
example : usable (rep 0x55 32) := ⟨by decide, by decide⟩

end Poc.Blockhash
