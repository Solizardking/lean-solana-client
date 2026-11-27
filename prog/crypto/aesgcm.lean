/-! AES-128 (FIPS 197) and AES-128-GCM (NIST SP 800-38D, 96-bit IV) in pure Lean + lsc
  AES-NI / PCLMULQDQ intrinsics. No tables: SubWord in the key schedule uses AESENCLAST on a
  broadcast word (ShiftRows is the identity when all four columns are equal), so the key
  schedule and the cipher are free of secret-indexed memory accesses.

  GHASH works on 128-bit values read big-endian from the block (x^0 = bit 127), multiplies with
  4 x VPCLMULQDQ, shifts the 255-bit product left by one and reduces modulo
  x^128 + x^7 + x^2 + x + 1 with scalar 64-bit shifts and xors.

  Context layout (`ctx`, 512 bytes, caller-owned):
    0   round keys (11 x 16)      176 H.lo, 184 H.hi      192 X.lo, 200 X.hi (GHASH acc)
    208 counter block (16)        224 keystream (16)      240 clmul products (64)
    304 SubWord scratch (16)      320 partial-block tmp   336 E(K, J0) (16)
  Vector registers used: v0, v1, v2, v3..v6, v12, v13. -/
namespace Aes
open LSC

def subWord (ctx x w : UInt64) : UInt64 :=
  let sc := ctx + 304
  let w := store32 sc x w
  let w := store32 (sc + 4) x w
  let w := store32 (sc + 8) x w
  let w := store32 (sc + 12) x w
  let w := vload128 12 sc w
  let w := vxor 13 13 13 w
  let w := vaesenclast 12 12 13 w
  let w := vstore128 12 sc w
  load32 sc w

partial def expandLoop (ctx i rc w : UInt64) : UInt64 :=
  if i == 44 then w else
    let t := load32 (ctx + 4 * (i - 1)) w
    let p := load32 (ctx + 4 * (i - 4)) t
    let (t, rc', w) :=
      if i % 4 == 0 then
        let s := subWord ctx (rotr32 t.toUInt32 8).toUInt64 p
        let rcn := if rc &&& 0x80 != 0 then ((rc <<< 1) ^^^ 0x11b) else rc <<< 1
        (s ^^^ rc, rcn, s)
      else (t, rc, p)
    let w := store32 (ctx + 4 * i) (p ^^^ t) w
    expandLoop ctx (i + 1) rc' w

/-- AES-128 key schedule: 16-byte key at `key` → 176 bytes of round keys at `ctx` -/
def expand (ctx key w : UInt64) : UInt64 :=
  let w := CU.copy ctx key 16 w
  expandLoop ctx 4 1 w

/-- one AES-128 block: 16 bytes at src → dst (may alias) -/
def block (ctx src dst w : UInt64) : UInt64 :=
  let w := vload128 0 src w
  let w := vxor128m 0 0 ctx w
  let w := vaesencm 0 0 (ctx + 16) w
  let w := vaesencm 0 0 (ctx + 32) w
  let w := vaesencm 0 0 (ctx + 48) w
  let w := vaesencm 0 0 (ctx + 64) w
  let w := vaesencm 0 0 (ctx + 80) w
  let w := vaesencm 0 0 (ctx + 96) w
  let w := vaesencm 0 0 (ctx + 112) w
  let w := vaesencm 0 0 (ctx + 128) w
  let w := vaesencm 0 0 (ctx + 144) w
  let w := vaesenclastm 0 0 (ctx + 160) w
  vstore128 0 dst w

-- ── GHASH ──────────────────────────────────────────────────────────────────
/-- X := X · H in GF(2^128) -/
def ghMul (ctx w : UInt64) : UInt64 :=
  let w := vload128 1 (ctx + 192) w
  let w := vload128 2 (ctx + 176) w
  let w := vclmul 3 1 2 0x00 w
  let w := vclmul 4 1 2 0x11 w
  let w := vclmul 5 1 2 0x01 w
  let w := vclmul 6 1 2 0x10 w
  let s := ctx + 240
  let w := vstore128 3 s w
  let w := vstore128 4 (s + 16) w
  let w := vstore128 5 (s + 32) w
  let w := vstore128 6 (s + 48) w
  let ll0 := load64 s w
  let ll1 := load64 (s + 8) ll0
  let hh0 := load64 (s + 16) ll1
  let hh1 := load64 (s + 24) hh0
  let a0 := load64 (s + 32) hh1
  let a1 := load64 (s + 40) a0
  let b0 := load64 (s + 48) a1
  let b1 := load64 (s + 56) b0
  let p0 := ll0
  let p1 := ll1 ^^^ a0 ^^^ b0
  let p2 := hh0 ^^^ a1 ^^^ b1
  let p3 := hh1
  let q3 := (p3 <<< 1) ||| (p2 >>> 63)
  let q2 := (p2 <<< 1) ||| (p1 >>> 63)
  let l1 := (p1 <<< 1) ||| (p0 >>> 63)
  let l0 := p0 <<< 1
  let eh := (l0 <<< 63) ^^^ (l0 <<< 62) ^^^ (l0 <<< 57)
  let zh := q3 ^^^ l1 ^^^ (l1 >>> 1) ^^^ (l1 >>> 2) ^^^ (l1 >>> 7) ^^^ eh ^^^ (eh >>> 1) ^^^ (eh >>> 2) ^^^ (eh >>> 7)
  let zl := q2 ^^^ l0 ^^^ ((l0 >>> 1) ||| (l1 <<< 63)) ^^^ ((l0 >>> 2) ||| (l1 <<< 62)) ^^^ ((l0 >>> 7) ||| (l1 <<< 57))
  let w := store64 (ctx + 192) zl b1
  store64 (ctx + 200) zh w

/-- absorb one full 16-byte block at p -/
def ghBlock (ctx p w : UInt64) : UInt64 :=
  let h := load64 p w
  let l := load64 (p + 8) h
  let xl := load64 (ctx + 192) l
  let xh := load64 (ctx + 200) xl
  let w := store64 (ctx + 192) (xl ^^^ bswap64 l) xh
  let w := store64 (ctx + 200) (xh ^^^ bswap64 h) w
  ghMul ctx w

partial def ghBytes (ctx p n w : UInt64) : UInt64 :=
  if n >= 16 then ghBytes ctx (p + 16) (n - 16) (ghBlock ctx p w)
  else if n == 0 then w else
    let t := ctx + 320
    let w := CU.zero t 16 w
    let w := CU.copy t p n w
    ghBlock ctx t w

-- ── GCM ────────────────────────────────────────────────────────────────────
/-- key setup: round keys and H = E(K, 0^128) -/
def gcmInit (ctx key w : UInt64) : UInt64 :=
  let w := expand ctx key w
  let w := CU.zero (ctx + 208) 16 w
  let w := block ctx (ctx + 208) (ctx + 224) w
  let h := load64 (ctx + 224) w
  let l := load64 (ctx + 232) h
  let w := store64 (ctx + 176) (bswap64 l) l
  store64 (ctx + 184) (bswap64 h) w

partial def xorBytes (dst src ks n w : UInt64) : UInt64 :=
  if n == 0 then w else
    let a := load8 src w
    let b := load8 ks a
    xorBytes (dst + 1) (src + 1) (ks + 1) (n - 1) (store8 dst (a ^^^ b) b)

-- ── VAES-256 CTR (2 blocks per AES op) ─────────────────────────────────────
/-- broadcast round-key table (11 × 32 B) in globals scratch; rebuilt from the active ctx
    on every wide CTR call so it always matches the key in `ctx`. -/
def rkTableAddr (w : UInt64) : UInt64 := globals w + 17408

partial def rkTableLoop (ctx tbl i w : UInt64) : UInt64 :=
  if i == 11 then w else
    let w := CU.copy (tbl + 32 * i) (ctx + 16 * i) 16 w
    let w := CU.copy (tbl + 32 * i + 16) (ctx + 16 * i) 16 w
    rkTableLoop ctx tbl (i + 1) w

def rkTable (ctx w : UInt64) : UInt64 := rkTableLoop ctx (rkTableAddr w) 0 w

/-- two AES-128 blocks at once (VAES ymm): 32 bytes of counter blocks at `src` → `dst`.
    Round keys come from the broadcast table (each 16-byte key duplicated in both lanes). -/
def block2 (ctx src dst w : UInt64) : UInt64 :=
  let tbl := rkTableAddr w
  let w := vload 0 src w
  let w := vload 1 tbl w
  let w := vxor 0 0 1 w
  let w := vaesenc256m 0 0 (tbl + 32) w
  let w := vaesenc256m 0 0 (tbl + 64) w
  let w := vaesenc256m 0 0 (tbl + 96) w
  let w := vaesenc256m 0 0 (tbl + 128) w
  let w := vaesenc256m 0 0 (tbl + 160) w
  let w := vaesenc256m 0 0 (tbl + 192) w
  let w := vaesenc256m 0 0 (tbl + 224) w
  let w := vaesenc256m 0 0 (tbl + 256) w
  let w := vaesenc256m 0 0 (tbl + 288) w
  let w := vaesenclast256m 0 0 (tbl + 320) w
  vstore 0 dst w

/-- the original one-block CTR loop -/
partial def ctrSlow (ctx src dst n c w : UInt64) : UInt64 :=
  if n == 0 then w else
    let w := store32 (ctx + 220) (bswap32 c.toUInt32).toUInt64 w
    let ks := ctx + 224
    let w := block ctx (ctx + 208) ks w
    if n >= 16 then
      let a := load64 src w
      let b := load64 (src + 8) a
      let k0 := load64 ks b
      let k1 := load64 (ks + 8) k0
      let w := store64 dst (a ^^^ k0) k1
      let w := store64 (dst + 8) (b ^^^ k1) w
      ctrSlow ctx (src + 16) (dst + 16) (n - 16) (c + 1) w
    else xorBytes dst src ks n w

/-- wide CTR: 32 bytes per iteration via block2; tail (< 32 B) falls back to `ctrSlow`. -/
partial def ctrVaes (ctx src dst n c w : UInt64) : UInt64 :=
  if n < 32 then ctrSlow ctx src dst n c w else
    let cb := globals w + 17760
    let ks := globals w + 17792
    let w := CU.copy cb (ctx + 208) 16 w
    let w := CU.copy (cb + 16) (ctx + 208) 16 w
    let w := store32 (cb + 12) (bswap32 c.toUInt32).toUInt64 w
    let w := store32 (cb + 28) (bswap32 (c + 1).toUInt32).toUInt64 w
    let w := block2 ctx cb ks w
    let a0 := load64 src w
    let a1 := load64 (src + 8) a0
    let a2 := load64 (src + 16) a1
    let a3 := load64 (src + 24) a2
    let k0 := load64 ks a3
    let k1 := load64 (ks + 8) k0
    let k2 := load64 (ks + 16) k1
    let k3 := load64 (ks + 24) k2
    let w := store64 dst (a0 ^^^ k0) k3
    let w := store64 (dst + 8) (a1 ^^^ k1) w
    let w := store64 (dst + 16) (a2 ^^^ k2) w
    let w := store64 (dst + 24) (a3 ^^^ k3) w
    ctrVaes ctx (src + 32) (dst + 32) (n - 32) (c + 2) w

/-- CTR mode from counter value `c` (J0 prefix already in ctx+208..220).
    Dispatches to the VAES-256 two-block path when the CPU offers VAES and at least
    32 bytes remain; GHASH stays on the 128-bit serial path (see PHASE2 notes). -/
partial def ctr (ctx src dst n c w : UInt64) : UInt64 :=
  if n >= 32 && Cpu.hasVaes w == 1 then ctrVaes ctx src dst n c (rkTable ctx w)
  else ctrSlow ctx src dst n c w

/-- J0 := iv || 1, E(K, J0) → ctx+336, X := 0 -/
def gcmStart (ctx iv w : UInt64) : UInt64 :=
  let w := CU.copy (ctx + 208) iv 12 w
  let w := store32 (ctx + 220) 0x01000000 w
  let w := block ctx (ctx + 208) (ctx + 336) w
  let w := store64 (ctx + 192) 0 w
  store64 (ctx + 200) 0 w

/-- finish GHASH with the length block and write the 16-byte tag to `tag` -/
def gcmTag (ctx alen n tag w : UInt64) : UInt64 :=
  let t := ctx + 320
  let w := store64 t (bswap64 (alen * 8)) w
  let w := store64 (t + 8) (bswap64 (n * 8)) w
  let w := ghBlock ctx t w
  let xl := load64 (ctx + 192) w
  let xh := load64 (ctx + 200) xl
  let e0 := load64 (ctx + 336) xh
  let e1 := load64 (ctx + 344) e0
  let w := store64 tag (bswap64 xh ^^^ e0) e1
  store64 (tag + 8) (bswap64 xl ^^^ e1) w

/-- AEAD seal: ciphertext (n bytes) then the 16-byte tag at `out` (out may equal pt) -/
def gcmSeal (ctx iv aad alen pt n out w : UInt64) : UInt64 :=
  let w := gcmStart ctx iv w
  let w := ctr ctx pt out n 2 w
  let w := ghBytes ctx aad alen w
  let w := ghBytes ctx out n w
  gcmTag ctx alen n (out + n) w

/-- AEAD open: n ciphertext bytes then a 16-byte tag at `ct`; plaintext → out (may equal ct).
    Returns 1 if authentic (plaintext written), 0 otherwise (out untouched). -/
def gcmOpen (ctx iv aad alen ct n out w : UInt64) : UInt64 :=
  let w := gcmStart ctx iv w
  let w := ghBytes ctx aad alen w
  let w := ghBytes ctx ct n w
  let t := ctx + 352
  let w := gcmTag ctx alen n t w
  let ok := CU.ctEq t (ct + n) 16 w
  if ok == 1 then after (ctr ctx ct out n 2 ok) 1 else after ok 0
end Aes
