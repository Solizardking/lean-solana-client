/-! X25519 (RFC 7748 §5) on the GF(2^255-19) field of `ed25519_gen.lean`. Montgomery ladder
  with a fixed 255 iterations and masked conditional swaps: no secret-dependent branches or
  memory indices. -/
namespace X25519
open LSC Ed

def feA24 : Fe := ⟨121665, 0, 0, 0, 0⟩

partial def ladder (w : UInt64) (k0 k1 k2 k3 : UInt64) (x1 x2 z2 x3 z3 : Fe) (swap t : UInt64) : Fe × UInt64 :=
  if t == 0 then
    let m := (0 : UInt64) - swap
    let (iv, w) := finv w (feSel m z3 z2)
    fmul w (feSel m x3 x2) iv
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
    let (aa, w) := fsq w a
    let b := fsub x2' z2'
    let (bb, w) := fsq w b
    let e := fsub aa bb
    let c := fadd x3' z3'
    let d := fsub x3' z3'
    let (da, w) := fmul w d a
    let (cb, w) := fmul w c b
    let (s1, w) := fsq w (fadd da cb)
    let nx3 := s1
    let (s2, w) := fsq w (fsub da cb)
    let (nz3, w) := fmul w x1 s2
    let (nx2, w) := fmul w aa bb
    let (t1, w) := fmul w feA24 e
    let (nz2, w) := fmul w e (fadd aa t1)
    ladder w k0 k1 k2 k3 x1 nx2 nz2 nx3 nz3 kt i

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
  let (lr, t) := ladder u3 k0 k1 k2 k3 x1 feOne feZero x1 feOne 0 255
  let r := feToWords lr
  let w := store64 out r.w0 t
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
