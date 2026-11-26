/-! QUIC v1 wire helpers and packet protection (RFC 9000 §16-17, RFC 9001 §5).
  KeySet layout (1152 bytes): 0 AEAD ctx (Aes, 512) · 512 header-protection ctx (Aes, 512) ·
  1024 iv (12) · 1040 secret (32) · 1072 key (16) · 1088 hp key (16) · 1104 nonce/mask scratch. -/
namespace Q
open LSC

-- ── big-endian and varint codecs ─────────────────────────────────────────
def be16 (p w : UInt64) : UInt64 := let a := load8 p w; (a <<< 8) ||| load8 (p + 1) a
def be32 (p w : UInt64) : UInt64 := let x := load32 p w; (bswap32 x.toUInt32).toUInt64
def put16 (p v w : UInt64) : UInt64 := let w := store8 p (v >>> 8) w; store8 (p + 1) (v &&& 255) w
def put32 (p v w : UInt64) : UInt64 := store32 p (bswap32 v.toUInt32).toUInt64 w

def varLen (v : UInt64) : UInt64 := if v < 64 then 1 else if v < 16384 then 2 else if v < 1073741824 then 4 else 8
/-- write v as a QUIC varint of `varLen v` bytes -/
def putVar (p v w : UInt64) : UInt64 :=
  if v < 64 then store8 p v w
  else if v < 16384 then put16 p (v ||| 0x4000) w
  else if v < 1073741824 then put32 p (v ||| 0x80000000) w
  else store64 p (bswap64 (v ||| 0xC000000000000000)) w
/-- write v as a 2-byte varint (v < 16384), for length fields patched later -/
def putVar2 (p v w : UInt64) : UInt64 := put16 p (v ||| 0x4000) w
/-- encoded length of the varint at p -/
def vlen (p w : UInt64) : UInt64 := (1 : UInt64) <<< (load8 p w >>> 6)
def getVar (p w : UInt64) : UInt64 :=
  let b := load8 p w
  let t := b >>> 6
  if t == 0 then b
  else if t == 1 then be16 p b &&& 0x3fff
  else if t == 2 then be32 p b &&& 0x3fffffff
  else bswap64 (load64 p b) &&& 0x3fffffffffffffff

-- ── keys ────────────────────────────────────────────────────────────────
def KS_SIZE : UInt64 := 1152
/-- derive AEAD key, iv and hp key from a 32-byte traffic secret (copied into the KeySet) -/
def deriveKeys (ks secret sc w : UInt64) : UInt64 :=
  let w := CU.copy (ks + 1040) secret 32 w
  let s := ks + 1040
  let w := Hk.expandLabel s "quic key" 0 0 (ks + 1072) 16 sc w
  let w := Hk.expandLabel s "quic iv" 0 0 (ks + 1024) 12 sc w
  let w := Hk.expandLabel s "quic hp" 0 0 (ks + 1088) 16 sc w
  let w := Aes.gcmInit ks (ks + 1072) w
  Aes.expand (ks + 512) (ks + 1088) w

/-- Initial secrets (RFC 9001 §5.2): client keys → cks, server keys → sks -/
def initialKeys (dcid dlen cks sks sc w : UInt64) : UInt64 :=
  let salt := sc + 16384
  let w := put32 salt 0x38762cf7 w
  let w := put32 (salt + 4) 0xf55934b3 w
  let w := put32 (salt + 8) 0x4d179ae6 w
  let w := put32 (salt + 12) 0xa4c80cad w
  let w := put32 (salt + 16) 0xccbb7f0a w
  let ini := salt + 32
  let w := Hk.extract salt 20 dcid dlen ini sc w
  let cs := salt + 64
  let w := Hk.expandLabel ini "client in" 0 0 cs 32 sc w
  let ss := salt + 96
  let w := Hk.expandLabel ini "server in" 0 0 ss 32 sc w
  let w := deriveKeys cks cs sc w
  deriveKeys sks ss sc w

/-- nonce = iv xor pn (left-padded) → ks+1104 -/
def nonce (ks pn w : UInt64) : UInt64 :=
  let n := ks + 1104
  let w := CU.copy n (ks + 1024) 12 w
  let x := load64 (n + 4) w
  store64 (n + 4) (x ^^^ bswap64 pn) x

/-- header-protection mask: AES-ECB(hp, sample) → ks+1120 -/
def hpMask (ks sample w : UInt64) : UInt64 := Aes.block (ks + 512) sample (ks + 1120) w

partial def xorMask (p m n w : UInt64) : UInt64 :=
  if n == 0 then w else
    let a := load8 p w
    let b := load8 m a
    xorMask (p + 1) (m + 1) (n - 1) (store8 p (a ^^^ b) b)

/-- Protect a packet in place. `pkt[0..pnOff+pnLen)` is the plaintext header (Length already
    final), the payload of `plen` bytes follows; afterwards pkt holds header ‖ ct ‖ tag
    (total pnOff + pnLen + plen + 16 bytes). -/
def protect (ks pkt pnOff pnLen pn plen w : UInt64) : UInt64 :=
  let hl := pnOff + pnLen
  let w := nonce ks pn w
  let w := Aes.gcmSeal ks (ks + 1104) pkt hl (pkt + hl) plen (pkt + hl) w
  let w := hpMask ks (pkt + pnOff + 4) w
  let m := ks + 1120
  let b0 := load8 pkt w
  let mk := load8 m b0
  let bits : UInt64 := if b0 &&& 0x80 != 0 then 0x0f else 0x1f
  let w := store8 pkt (b0 ^^^ (mk &&& bits)) mk
  xorMask (pkt + pnOff) (m + 1) pnLen w

/-- RFC 9000 A.3 -/
def decodePn (largest trunc pnLen : UInt64) : UInt64 :=
  let expected := largest + 1
  let win : UInt64 := (1 : UInt64) <<< (pnLen * 8)
  let hwin := win / 2
  let mask := win - 1
  let cand := (expected &&& ~~~mask) ||| trunc
  if cand + hwin <= expected && cand < ((1 : UInt64) <<< 62) - win then cand + win
  else if cand > expected + hwin && cand >= win then cand - win
  else cand

/-- Remove protection in place. `pkt` starts the packet, `endp` is one past its last byte
    (for long headers pnOff + Length). `expect` = largest pn seen + 1 (0 if none).
    On success returns pn ‖ ((pnLen-1) << 62) with bit 61 set; the plaintext payload is at
    pkt + pnOff + pnLen, length endp - that - 16. Returns 0 on authentication failure. -/
def unprotect (ks pkt pnOff endp expect w : UInt64) : UInt64 :=
  if endp < pkt + pnOff + 20 then after w 0 else
  let w := hpMask ks (pkt + pnOff + 4) w
  let m := ks + 1120
  let b0 := load8 pkt w
  let mk := load8 m b0
  let bits : UInt64 := if b0 &&& 0x80 != 0 then 0x0f else 0x1f
  let b0 := b0 ^^^ (mk &&& bits)
  let w := store8 pkt b0 mk
  let pnLen := (b0 &&& 3) + 1
  let w := xorMask (pkt + pnOff) (m + 1) pnLen w
  let t1 := load8 (pkt + pnOff) w
  let t2 := load8 (pkt + pnOff + 1) t1
  let t3 := load8 (pkt + pnOff + 2) t2
  let t4 := load8 (pkt + pnOff + 3) t3
  let trunc :=
    if pnLen == 1 then t1 else if pnLen == 2 then (t1 <<< 8) ||| t2
    else if pnLen == 3 then (t1 <<< 16) ||| (t2 <<< 8) ||| t3
    else (t1 <<< 24) ||| (t2 <<< 16) ||| (t3 <<< 8) ||| t4
  let largest := expect - 1
  let pn := decodePn largest trunc pnLen
  let hl := pnOff + pnLen
  let w := nonce ks pn t4
  let clen := endp - (pkt + hl) - 16
  let ok := Aes.gcmOpen ks (ks + 1104) pkt hl (pkt + hl) clen (pkt + hl) w
  if ok == 1 then pn ||| ((pnLen - 1) <<< 62) ||| ((1 : UInt64) <<< 61) else 0
end Q
