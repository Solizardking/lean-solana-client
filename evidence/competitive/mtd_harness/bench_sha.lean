import Crypto.Sha256
import Crypto.Sha512
import BenchUtil
def mk (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    b := b.push 0x5a
  return b
def main : IO Unit := do
  B.pin 2
  let n := 16777216
  let buf := mk n
  let t0 ← B.nowNs
  let mut acc : UInt64 := 0
  for _ in [0:4] do
    let h := Sha256.hash buf
    acc := acc + h[0]!.toUInt64
  let t1 ← B.nowNs
  for _ in [0:4] do
    let h := Sha512.hash buf
    acc := acc + h[0]!.toUInt64
  let t2 ← B.nowNs
  IO.println s!"sha256 64MiB MB/s={(4 * n.toUInt64) * 1000 / (t1 - t0)} sha512 64MiB MB/s={(4 * n.toUInt64) * 1000 / (t2 - t1)} acc={acc}"
