/-! Experimental lsc writer of the 150-byte legacy System transfer message.
Public account bytes only; no signatures, private keys, RPC or TPU.
The fixture caller uses distinct 32-byte synthetic keys and blockhash.
This is a separate writer from tx.lean, not a refinement proof. -/
namespace UnsignedMessage
open LSC
def write (payer recipient blockhash lamports out w : UInt64) : UInt64 :=
  let w := store8 out 1 w
  let w := store8 (out + 1) 0 w
  let w := store8 (out + 2) 1 w
  let w := store8 (out + 3) 3 w
  let w := CU.copy (out + 4) payer 32 w
  let w := CU.copy (out + 36) recipient 32 w
  let w := CU.zero (out + 68) 32 w
  let w := CU.copy (out + 100) blockhash 32 w
  let w := store8 (out + 132) 1 w
  let w := store8 (out + 133) 2 w
  let w := store8 (out + 134) 2 w
  let w := store8 (out + 135) 0 w
  let w := store8 (out + 136) 1 w
  let w := store8 (out + 137) 12 w
  let w := store32 (out + 138) 2 w
  store64 (out + 142) lamports w
end UnsignedMessage
