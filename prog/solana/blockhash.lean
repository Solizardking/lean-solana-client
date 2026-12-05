/-! Blockhash injection, ported from Listen's `blockhash-cache` crate
    (piotrostr/listen): the runtime counterpart of the specification in
    `Poc/Blockhash.lean`.

    Listen's `inject_blockhash_into_encoded_tx` decodes a serialized
    transaction, replaces `message.recent_blockhash`, and re-encodes. Here
    the transaction is already a byte buffer in the layout our builders
    emit ([shortvec sig count][sigs][header 3][shortvec key count][keys]
    [recent blockhash 32][instructions]), so injection is a single 32-byte
    copy at the offset read from the transaction's own header bytes —
    no decode/re-encode, and (per the proven `injectAt_*` theorems in
    Poc/Blockhash.lean) nothing else in the buffer changes.

    WARNING, proven by the vectors: injection after signing invalidates
    the signature, because the signature covers the message. Our builders
    (SolTx.transfer, SolVote.voteTx) take the blockhash as an input and
    sign afterwards, which is the correct order; this module exists for
    re-targeting an unsigned (or to-be-re-signed) buffer, exactly the
    position Listen's function occupies in its pipeline (it injects into
    unsigned encoded transactions returned by Jupiter/LiFi). -/
namespace SolBlockhash
open LSC QC

/-- pointer to the `recent_blockhash` field of the serialized legacy
    transaction at `tx`, computed from its header bytes: signature count
    at `tx`, key count at message + 3 -/
def bhPtr (tx w : UInt64) : UInt64 :=
  let sc := load8 tx w
  let msg := tx + 1 + 64 * sc
  let kc := load8 (msg + 3) sc
  after kc (msg + 4 + 32 * kc)

/-- writes the 32-byte blockhash at `blockhash` into the transaction at
    `tx`; returns a cursor just past the blockhash field -/
def inject (tx blockhash w : UInt64) : UInt64 :=
  let p := bhPtr tx w
  wcp p blockhash 32

/-- 1 iff the `n` bytes at `p` are all zero -/
partial def isZero (p n w : UInt64) : UInt64 :=
  if n == 0 then after w 1
  else
    let x := load8 p w
    if x == 0 then isZero (p + 1) (n - 1) x else after x 0

/-- 1 iff the 32-byte hash at `p` is usable as a fresh blockhash, i.e.
    not the all-zero default — the guard in Listen's
    `BlockhashCache::get_blockhash`, which fetches instead of ever
    handing out `Hash::default()` -/
def usable (p w : UInt64) : UInt64 :=
  let z := isZero p 32 w
  if z == 1 then after z 0 else after z 1
end SolBlockhash
