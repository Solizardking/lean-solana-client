/-! Ed25519 (RFC 8032) in pure Lean + lsc intrinsics.

  Field: GF(2^255-19), 5x51-bit limbs (`ed25519_gen.lean`, generated). Points: extended
  twisted Edwards coordinates (X:Y:Z:T), x = X/Z, y = Y/Z, xy = T/Z.

  Timing: secret-dependent work (key expansion, [a]B, [r]B, S = r + k·a mod L) is branch-free:
  the field and scalar code use only ALU ops and `mul`, carries/borrows are computed with bit
  logic, and scalar multiplication is a fixed 256-step double-and-add-always ladder with a
  masked select. SHA-512 has no data-dependent branches. Verification handles only public
  data and is variable-time (bit-dependent additions, early rejects); that is intended. -/
namespace Ed
open LSC

-- ── field helpers ──────────────────────────────────────────────────────────
partial def sqn (w : UInt64) (a : Fe) (n : UInt64) : Fe × UInt64 :=
  if n == 0 then (a, w) else let (a, w) := fsq w a; sqn w a (n - 1)

/-- z^(2^250 - 1) and z^11 (shared prefix of inversion and the square-root power) -/
structure Pre where
  t250 : Fe
  z11 : Fe
deriving Inhabited

def chain (w : UInt64) (z : Fe) : Pre × UInt64 :=
  let (t0, w) := fsq w z          -- 2
  let (t1, w) := sqn w t0 2       -- 8
  let (t1, w) := fmul w z t1      -- 9
  let (z11, w) := fmul w t0 t1    -- 11
  let (t2, w) := fsq w z11        -- 22
  let (t1, w) := fmul w t1 t2     -- 2^5 - 1
  let (t2, w) := sqn w t1 5
  let (t1, w) := fmul w t2 t1     -- 2^10 - 1
  let (t2, w) := sqn w t1 10
  let (t2, w) := fmul w t2 t1     -- 2^20 - 1
  let (t3, w) := sqn w t2 20
  let (t2, w) := fmul w t3 t2     -- 2^40 - 1
  let (t2, w) := sqn w t2 10
  let (t1, w) := fmul w t2 t1     -- 2^50 - 1
  let (t2, w) := sqn w t1 50
  let (t2, w) := fmul w t2 t1     -- 2^100 - 1
  let (t3, w) := sqn w t2 100
  let (t2, w) := fmul w t3 t2     -- 2^200 - 1
  let (t2, w) := sqn w t2 50
  let (t1, w) := fmul w t2 t1     -- 2^250 - 1
  (⟨t1, z11⟩, w)

/-- z^(p-2) = z^(2^255 - 21) -/
def finv (w : UInt64) (z : Fe) : Fe × UInt64 :=
  let (c, w) := chain w z
  let (t, w) := sqn w c.t250 5
  fmul w t c.z11
/-- z^((p-5)/8) = z^(2^252 - 3) -/
def fpow22523 (w : UInt64) (z : Fe) : Fe × UInt64 :=
  let (c, w) := chain w z
  let (t, w) := sqn w c.t250 2
  fmul w t z

/-- canonical representative (fully reduced, limbs < 2^51), branch-free -/
def freeze (a : Fe) : Fe :=
  let a := fcarry a.l0 a.l1 a.l2 a.l3 a.l4
  let a := fcarry a.l0 a.l1 a.l2 a.l3 a.l4
  let q := (a.l0 + 19) >>> 51
  let q := (a.l1 + q) >>> 51
  let q := (a.l2 + q) >>> 51
  let q := (a.l3 + q) >>> 51
  let q := (a.l4 + q) >>> 51
  let x0 := a.l0 + 19 * q
  let x1 := a.l1 + (x0 >>> 51)
  let x2 := a.l2 + (x1 >>> 51)
  let x3 := a.l3 + (x2 >>> 51)
  let x4 := a.l4 + (x3 >>> 51)
  ⟨x0 &&& M51, x1 &&& M51, x2 &&& M51, x3 &&& M51, x4 &&& M51⟩

structure W4 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
deriving Inhabited

def feToWords (a : Fe) : W4 :=
  let a := freeze a
  ⟨a.l0 ||| (a.l1 <<< 51), (a.l1 >>> 13) ||| (a.l2 <<< 38), (a.l2 >>> 26) ||| (a.l3 <<< 25),
   (a.l3 >>> 39) ||| (a.l4 <<< 12)⟩

def feOfWords (w0 w1 w2 w3 : UInt64) : Fe :=
  ⟨w0 &&& M51, ((w0 >>> 51) ||| (w1 <<< 13)) &&& M51, ((w1 >>> 38) ||| (w2 <<< 26)) &&& M51,
   ((w2 >>> 25) ||| (w3 <<< 39)) &&& M51, (w3 >>> 12) &&& M51⟩

/-- 1 if a == b (mod p), else 0 (branch-free) -/
def feEq (a b : Fe) : UInt64 :=
  let x := freeze a
  let y := freeze b
  let d := (x.l0 ^^^ y.l0) ||| (x.l1 ^^^ y.l1) ||| (x.l2 ^^^ y.l2) ||| (x.l3 ^^^ y.l3) ||| (x.l4 ^^^ y.l4)
  (1 : UInt64) - ((d ||| ((0 : UInt64) - d)) >>> 63)

def fneg (a : Fe) : Fe := fsub feZero a
def feParity (a : Fe) : UInt64 := (freeze a).l0 &&& 1

-- ── points ────────────────────────────────────────────────────────────────
structure Ge where
  x : Fe
  y : Fe
  z : Fe
  t : Fe
deriving Inhabited

def geZero : Ge := ⟨feZero, feOne, feOne, feZero⟩
def geBase : Ge := ⟨feBx, feBy, feOne, feBt⟩

/-- RFC 8032 §5.1.4 addition (complete for a = -1) -/
def geAdd (w : UInt64) (p q : Ge) : Ge × UInt64 :=
  let (a, w) := fmul w (fsub p.y p.x) (fsub q.y q.x)
  let (b, w) := fmul w (fadd p.y p.x) (fadd q.y q.x)
  let (t, w) := fmul w p.t feD2
  let (c, w) := fmul w t q.t
  let (d, w) := fmul w (fadd p.z p.z) q.z
  let e := fsub b a
  let f := fsub d c
  let g := fadd d c
  let h := fadd b a
  let (x, w) := fmul w e f
  let (y, w) := fmul w g h
  let (z, w) := fmul w f g
  let (t, w) := fmul w e h
  (⟨x, y, z, t⟩, w)

def geDbl (w : UInt64) (p : Ge) : Ge × UInt64 :=
  let (a, w) := fsq w p.x
  let (b, w) := fsq w p.y
  let (c0, w) := fsq w p.z
  let c := fadd c0 c0
  let h := fadd a b
  let (s, w) := fsq w (fadd p.x p.y)
  let e := fsub h s
  let g := fsub a b
  let f := fadd c g
  let (x, w) := fmul w e f
  let (y, w) := fmul w g h
  let (z, w) := fmul w f g
  let (t, w) := fmul w e h
  (⟨x, y, z, t⟩, w)

def geNeg (p : Ge) : Ge := ⟨fneg p.x, p.y, p.z, fneg p.t⟩

/-- constant-time select: m = all-ones → a, m = 0 → b -/
def feSel (m : UInt64) (a b : Fe) : Fe :=
  let n := ~~~m
  ⟨(a.l0 &&& m) ||| (b.l0 &&& n), (a.l1 &&& m) ||| (b.l1 &&& n), (a.l2 &&& m) ||| (b.l2 &&& n),
   (a.l3 &&& m) ||| (b.l3 &&& n), (a.l4 &&& m) ||| (b.l4 &&& n)⟩
def geSel (m : UInt64) (a b : Ge) : Ge :=
  ⟨feSel m a.x b.x, feSel m a.y b.y, feSel m a.z b.z, feSel m a.t b.t⟩

/-- bit i (0..255) of the 256-bit scalar (s0..s3). `i` is public. -/
def bitAt (s0 s1 s2 s3 i : UInt64) : UInt64 :=
  let j := i >>> 6
  let w := if j == 0 then s0 else if j == 1 then s1 else if j == 2 then s2 else s3
  (w >>> (i &&& 63)) &&& 1

/-- [s]P, constant time in s: 256 doublings and 256 additions, masked select -/
partial def ladder (w : UInt64) (s0 s1 s2 s3 : UInt64) (p acc : Ge) (i : UInt64) : Ge × UInt64 :=
  if i == 0 then (acc, w) else
    let j := i - 1
    let (acc, w) := geDbl w acc
    let (q, w) := geAdd w acc p
    let m : UInt64 := (0 : UInt64) - bitAt s0 s1 s2 s3 j
    ladder w s0 s1 s2 s3 p (geSel m q acc) j

def scalarMulCT (w : UInt64) (s0 s1 s2 s3 : UInt64) (p : Ge) : Ge × UInt64 :=
  ladder w s0 s1 s2 s3 p geZero 256

/-- [s]B + [h]P, variable time (verification only: public inputs) -/
partial def straus (w : UInt64) (s0 s1 s2 s3 h0 h1 h2 h3 : UInt64) (b p bp acc : Ge) (i : UInt64) : Ge × UInt64 :=
  if i == 0 then (acc, w) else
    let j := i - 1
    let (acc, w) := geDbl w acc
    let x := bitAt s0 s1 s2 s3 j
    let y := bitAt h0 h1 h2 h3 j
    let (acc, w) := if x == 1 then (if y == 1 then geAdd w acc bp else geAdd w acc b)
               else (if y == 1 then geAdd w acc p else (acc, w))
    straus w s0 s1 s2 s3 h0 h1 h2 h3 b p bp acc j

def geEncode (w : UInt64) (p : Ge) : W4 × UInt64 :=
  let (zi, w) := finv w p.z
  let (x, w) := fmul w p.x zi
  let (y, w) := fmul w p.y zi
  let r := feToWords y
  (⟨r.w0, r.w1, r.w2, r.w3 ||| (feParity x <<< 63)⟩, w)

structure Dec where
  ok : UInt64
  p : Ge
deriving Inhabited

/-- RFC 8032 §5.1.3 decoding (variable time; public inputs only) -/
def geDecode (w : UInt64) (w0 w1 w2 w3 : UInt64) : Dec × UInt64 :=
  let sign := w3 >>> 63
  let y3 := w3 &&& 0x7fffffffffffffff
  -- reject non-canonical y >= p
  let big := y3 == 0x7fffffffffffffff && w2 == 0xffffffffffffffff && w1 == 0xffffffffffffffff &&
             w0 >= 0xffffffffffffffed
  if big then (⟨0, geZero⟩, w) else
  let y := feOfWords w0 w1 w2 y3
  let (y2, w) := fsq w y
  let u := fsub y2 feOne
  let (dy2, w) := fmul w feD y2
  let v := fadd dy2 feOne
  let (v2, w) := fsq w v
  let (v3, w) := fmul w v2 v
  let (v6, w) := fsq w v3
  let (v7, w) := fmul w v6 v
  let (uv7, w) := fmul w u v7
  let (pw, w) := fpow22523 w uv7
  let (x1, w) := fmul w u v3
  let (x, w) := fmul w x1 pw
  let (xs, w) := fsq w x
  let (vx2, w) := fmul w v xs
  let ok1 := feEq vx2 u
  let ok2 := feEq vx2 (fneg u)
  if ok1 == 0 && ok2 == 0 then (⟨0, geZero⟩, w) else
  let (x, w) := if ok1 == 1 then (x, w) else fmul w x feSqrtM1
  let xz := feEq x feZero
  if xz == 1 && sign == 1 then (⟨0, geZero⟩, w) else
  let x := if feParity x != sign then fneg x else x
  let (t, w) := fmul w x y
  (⟨1, ⟨x, y, feOne, t⟩⟩, w)

-- ── scalars mod L = 2^252 + 27742317777372353535851937790883648493 ─────────
def L0 : UInt64 := 0x5812631a5cf5d3ed
def L1 : UInt64 := 0x14def9dea2f79cd6
def L2 : UInt64 := 0
def L3 : UInt64 := 0x1000000000000000

def wordAt (h : W8) (j : UInt64) : UInt64 :=
  if j == 0 then h.w0 else if j == 1 then h.w1 else if j == 2 then h.w2 else if j == 3 then h.w3 else
  if j == 4 then h.w4 else if j == 5 then h.w5 else if j == 6 then h.w6 else h.w7

def borrow (a b d : UInt64) : UInt64 := (((~~~a) &&& b) ||| ((~~~(a ^^^ b)) &&& d)) >>> 63

/-- h mod L for a 512-bit h, by 512 shift-and-conditionally-subtract steps (branch-free in h) -/
partial def redL (h : W8) (i r0 r1 r2 r3 : UInt64) : W4 :=
  if i == 0 then ⟨r0, r1, r2, r3⟩ else
    let j := i - 1
    let bit := (wordAt h (j >>> 6) >>> (j &&& 63)) &&& 1
    let n0 := (r0 <<< 1) ||| bit
    let n1 := (r1 <<< 1) ||| (r0 >>> 63)
    let n2 := (r2 <<< 1) ||| (r1 >>> 63)
    let n3 := (r3 <<< 1) ||| (r2 >>> 63)
    let d0 := n0 - L0
    let b0 := borrow n0 L0 d0
    let d1 := n1 - L1 - b0
    let b1 := borrow n1 L1 d1
    let d2 := n2 - L2 - b1
    let b2 := borrow n2 L2 d2
    let d3 := n3 - L3 - b2
    let b3 := borrow n3 L3 d3
    let m := b3 - 1          -- all ones iff n >= L
    let k := ~~~m
    redL h j ((d0 &&& m) ||| (n0 &&& k)) ((d1 &&& m) ||| (n1 &&& k)) ((d2 &&& m) ||| (n2 &&& k))
      ((d3 &&& m) ||| (n3 &&& k))

def reduce512 (h : W8) : W4 := redL h 512 0 0 0 0

/-- 1 if the little-endian 256-bit s < L (variable time: public S in verify) -/
def ltL (s0 s1 s2 s3 : UInt64) : Bool :=
  if s3 != L3 then s3 < L3 else if s2 != L2 then s2 < L2 else if s1 != L1 then s1 < L1 else s0 < L0

-- ── memory helpers ───────────────────────────────────────────────────────
def ld4 (p w : UInt64) : UInt64 := load64 p w

/-- region for ed25519 temporaries (globals bss; single-threaded) -/
def edScratch (w : UInt64) : UInt64 := globals w + 36864

def store4 (p : UInt64) (x : W4) (w : UInt64) : UInt64 :=
  let w := store64 p x.w0 w
  let w := store64 (p + 8) x.w1 w
  let w := store64 (p + 16) x.w2 w
  store64 (p + 24) x.w3 w

/-- SHA-512 of (a 32 B ‖ b 32 B ‖ msg) → reduced mod L. `buf` must hold 64 + len bytes. -/
def hashToScalar (buf a b msg len w : UInt64) : W4 :=
  let w := Sha2.copyBytes buf a 32 w
  let w := Sha2.copyBytes (buf + 32) b 32 w
  let w := Sha2.copyBytes (buf + 64) msg len w
  let hp := edScratch w
  let w := Sha2.sha512Raw buf (64 + len) hp w
  let h0 := load64 hp w
  let h1 := load64 (hp + 8) h0
  let h2 := load64 (hp + 16) h1
  let h3 := load64 (hp + 24) h2
  let h4 := load64 (hp + 32) h3
  let h5 := load64 (hp + 40) h4
  let h6 := load64 (hp + 48) h5
  let h7 := load64 (hp + 56) h6
  let r := reduce512 ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  ⟨after h7 r.w0, r.w1, r.w2, r.w3⟩   -- result carries the hash's effect token

/-- expand a 32-byte seed: writes clamped a (32 B) at sc+64 and prefix (32 B) at sc+96 -/
def expand (seed sc w : UInt64) : UInt64 :=
  let w := Sha2.sha512Raw seed 32 (sc + 64) w
  let a0 := load64 (sc + 64) w
  let w := store64 (sc + 64) (a0 &&& 0xfffffffffffffff8) a0
  let a3 := load64 (sc + 88) w
  store64 (sc + 88) ((a3 &&& 0x7fffffffffffffff) ||| 0x4000000000000000) a3

/-- public key (32 B at `pk`) from a 32-byte seed -/
def publicKey (seed pk w : UInt64) : UInt64 :=
  let sc := edScratch w
  let w := expand seed sc w
  let a0 := load64 (sc + 64) w
  let a1 := load64 (sc + 72) a0
  let a2 := load64 (sc + 80) a1
  let a3 := load64 (sc + 88) a2
  let (g, t) := scalarMulCT a3 a0 a1 a2 a3 geBase
  let (e, t) := geEncode t g
  store4 pk e t

/-- RFC 8032 §5.1.6 sign: 64-byte signature at `sig`. `buf` needs 64 + len bytes. -/
def sign (seed pk msg len sig buf w : UInt64) : UInt64 :=
  let sc := edScratch w
  let w := expand seed sc w
  -- r = SHA-512(prefix ‖ M) mod L  (prefix is at sc+96; hash (prefix ‖ msg) via buf)
  let w := Sha2.copyBytes buf (sc + 96) 32 w
  let w := Sha2.copyBytes (buf + 32) msg len w
  let w := Sha2.sha512Raw buf (32 + len) (sc + 128) w
  let h0 := load64 (sc + 128) w
  let h1 := load64 (sc + 136) h0
  let h2 := load64 (sc + 144) h1
  let h3 := load64 (sc + 152) h2
  let h4 := load64 (sc + 160) h3
  let h5 := load64 (sc + 168) h4
  let h6 := load64 (sc + 176) h5
  let h7 := load64 (sc + 184) h6
  let r := reduce512 ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  let (g, t) := scalarMulCT h7 r.w0 r.w1 r.w2 r.w3 geBase
  let (e, t) := geEncode t g
  let w := store4 sig e t
  -- k = SHA-512(R ‖ A ‖ M) mod L
  let k := hashToScalar buf sig pk msg len w
  let a0 := load64 (sc + 64) (after w k.w0)
  let a1 := load64 (sc + 72) a0
  let a2 := load64 (sc + 80) a1
  let a3 := load64 (sc + 88) a2
  -- S = (r + k·a) mod L
  let s := reduce512 (mulAdd256 k.w0 k.w1 k.w2 k.w3 a0 a1 a2 a3 r.w0 r.w1 r.w2 r.w3)
  store4 (sig + 32) s a3

/-- RFC 8032 §5.1.7 verify (cofactorless: encode([S]B − [k]A) == R). Returns 1 / 0. -/
def verify (pk msg len sig buf w : UInt64) : UInt64 :=
  let a0 := load64 pk w
  let a1 := load64 (pk + 8) a0
  let a2 := load64 (pk + 16) a1
  let a3 := load64 (pk + 24) a2
  let s0 := load64 (sig + 32) a3
  let s1 := load64 (sig + 40) s0
  let s2 := load64 (sig + 48) s1
  let s3 := load64 (sig + 56) s2
  let r0 := load64 sig s3
  let r1 := load64 (sig + 8) r0
  let r2 := load64 (sig + 16) r1
  let r3 := load64 (sig + 24) r2
  if !(ltL s0 s1 s2 s3) then after r3 0 else
  let (dA, t) := geDecode r3 a0 a1 a2 a3
  if dA.ok == 0 then after t 0 else
  let k := hashToScalar buf sig pk msg len t
  let na := geNeg dA.p
  let b := geBase
  let (bp, t) := geAdd k.w0 b na
  let (q, t) := straus t s0 s1 s2 s3 k.w0 k.w1 k.w2 k.w3 b na bp geZero 256
  let (e, t) := geEncode t q
  let ok := e.w0 == r0 && e.w1 == r1 && e.w2 == r2 && e.w3 == r3
  after t (if ok then 1 else 0)
/-- 1 if [8]P is the identity (P has small order) -/
def isSmallOrder (w : UInt64) (p : Ge) : UInt64 × UInt64 :=
  let (q, w) := geDbl w p
  let (q, w) := geDbl w q
  let (q, w) := geDbl w q
  (feEq q.x feZero, w)

/-- Strict verify (the rules of ed25519-dalek `verify_strict`, which Solana uses): RFC 8032
    verify plus rejection of small-order public keys A and small-order or undecodable R. -/
def verifyStrict (pk msg len sig buf w : UInt64) : UInt64 :=
  let a0 := load64 pk w
  let a1 := load64 (pk + 8) a0
  let a2 := load64 (pk + 16) a1
  let a3 := load64 (pk + 24) a2
  let r0 := load64 sig a3
  let r1 := load64 (sig + 8) r0
  let r2 := load64 (sig + 16) r1
  let r3 := load64 (sig + 24) r2
  let (dA, t) := geDecode r3 a0 a1 a2 a3
  let (dR, t) := geDecode t r0 r1 r2 r3
  if dA.ok == 0 || dR.ok == 0 then after t 0 else
  let (sA, t) := isSmallOrder t dA.p
  let (sR, t) := isSmallOrder t dR.p
  if sA == 1 || sR == 1 then after t 0 else
  verify pk msg len sig buf t
end Ed
