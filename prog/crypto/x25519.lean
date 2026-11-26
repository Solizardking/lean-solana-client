/-! X25519 (RFC 7748 §5) on the GF(2^255-19) field of `ed25519_gen.lean`. Montgomery ladder
  with a fixed 255 iterations and masked conditional swaps: no secret-dependent branches or
  memory indices. -/
namespace X25519
open LSC Ed

def feA24 : Fe := ⟨121665, 0, 0, 0, 0⟩

partial def ladder (k0 k1 k2 k3 : UInt64) (x1 x2 z2 x3 z3 : Fe) (swap t : UInt64) : Fe :=
  if t == 0 then
    let m := (0 : UInt64) - swap
    fmul (feSel m x3 x2) (finv (feSel m z3 z2))
  else
    let i := t - 1
    let kt := bitAt k0 k1 k2 k3 i
    let s := swap ^^^ kt
    let m := (0 : UInt64) - s
    let x2' := feSel m x3 x2
    let x3' := feSel m x2 x3
    let z2' := feSel m z3 z2
    let z3' := feSel m z2 z3
    let a := fadd x2' z2'
    let aa := fsq a
    let b := fsub x2' z2'
    let bb := fsq b
    let e := fsub aa bb
    let c := fadd x3' z3'
    let d := fsub x3' z3'
    let da := fmul d a
    let cb := fmul c b
    let nx3 := fsq (fadd da cb)
    let nz3 := fmul x1 (fsq (fsub da cb))
    let nx2 := fmul aa bb
    let nz2 := fmul e (fadd aa (fmul feA24 e))
    ladder k0 k1 k2 k3 x1 nx2 nz2 nx3 nz3 kt i

/-- out := X25519(k, u); 32-byte little-endian scalar at k, u-coordinate at u -/
def x25519 (k u out w : UInt64) : UInt64 :=
  let k0 := load64 k w
  let k1 := load64 (k + 8) k0
  let k2 := load64 (k + 16) k1
  let k3 := load64 (k + 24) k2
  let u0 := load64 u k3
  let u1 := load64 (u + 8) u0
  let u2 := load64 (u + 16) u1
  let u3 := load64 (u + 24) u2
  let k0 := k0 &&& 0xfffffffffffffff8
  let k3 := (k3 &&& 0x7fffffffffffffff) ||| 0x4000000000000000
  let x1 := feOfWords u0 u1 u2 u3
  let r := feToWords (ladder k0 k1 k2 k3 x1 feOne feZero x1 feOne 0 255)
  let w := store64 out r.w0 u3
  let w := store64 (out + 8) r.w1 w
  let w := store64 (out + 16) r.w2 w
  store64 (out + 24) r.w3 w

/-- public key: X25519(k, 9) -/
def publicKey (k out w : UInt64) : UInt64 :=
  let b := globals w + 40960
  let w := CU.zero b 32 w
  let w := store8 b 9 w
  x25519 k b out w
end X25519
