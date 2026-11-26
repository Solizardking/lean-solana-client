/-! Solana legacy transaction: one System Program transfer, signed with the lsc ed25519.
    Layout: [1][sig 64][msg]; msg = header (1 signer, 0 ro-signed, 1 ro-unsigned) · 3 keys
    (payer, to, system) · recent blockhash · 1 instruction (prog 2, accts [0,1], data = u32 2 ‖ u64 lamports). -/
namespace SolTx
open LSC QC

/-- writes the transaction at `out`; returns its length (215 bytes) -/
def transfer (seed to blockhash lamports out buf w : UInt64) : UInt64 :=
  let pk := buf
  let w := Ed.publicKey seed pk w
  let m := out + 65
  let p := w8 (after w m) 1
  let p := w8 p 0
  let p := w8 p 1
  let p := w8 p 3
  let p := wcp p pk 32
  let p := wcp p to 32
  let p := after (CU.zero p 32 p) (p + 32)
  let p := wcp p blockhash 32
  let p := w8 p 1
  let p := w8 p 2
  let p := w8 p 2
  let p := w8 p 0
  let p := w8 p 1
  let p := w8 p 12
  let p := after (store32 p 2 p) (p + 4)
  let p := after (store64 p lamports p) (p + 8)
  let mlen := p - m
  let w := store8 out 1 p
  let w := Ed.sign seed pk m mlen (out + 1) (buf + 64) w
  after w (65 + mlen)
end SolTx
