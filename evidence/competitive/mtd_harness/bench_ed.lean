import Crypto.Ed25519
import BenchUtil
def main : IO Unit := do
  B.pin 2
  let seed := Hex.decode "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
  let pk := Ed25519.publicKey seed
  let msg := ByteArray.empty
  let ops := 2000
  let t0 ← B.nowNs
  let mut sig := ByteArray.empty
  for _ in [0:ops] do
    sig := Ed25519.sign seed pk msg
  let t1 ← B.nowNs
  let mut ok := 0
  for _ in [0:ops] do
    if Ed25519.verify pk sig msg then
      ok := ok + 1
  let t2 ← B.nowNs
  IO.println s!"ed25519 verify/s={ops.toUInt64 * 1000000000 / (t2 - t1)} sign/s={ops.toUInt64 * 1000000000 / (t1 - t0)} verified_ok={ok}"
