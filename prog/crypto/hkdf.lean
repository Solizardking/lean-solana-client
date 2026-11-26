/-! HMAC-SHA256 (RFC 2104 / 4231), HKDF (RFC 5869) and TLS 1.3 HKDF-Expand-Label (RFC 8446
  §7.1) on raw memory. `sc` is caller scratch of at least 192 + message bytes. -/
namespace Hk
open LSC

partial def xorFill (p c n w : UInt64) : UInt64 :=
  if n == 0 then w else
    let x := load8 p w
    xorFill (p + 1) c (n - 1) (store8 p (x ^^^ c) x)

/-- HMAC-SHA256(key[klen], msg[mlen]) → 32 bytes at out. Scratch layout: [0,64) key block,
    [64,128) pad, [128, 128+max(mlen,32)) message staging, then 64 bytes. -/
def hmac (key klen msg mlen out sc w : UInt64) : UInt64 :=
  let kb := sc
  let w := CU.zero kb 64 w
  let w := if klen > 64 then Sha2.sha256Raw key klen kb w else CU.copy kb key klen w
  let buf := sc + 64
  -- inner: (K ^ ipad) || msg
  let w := CU.copy buf kb 64 w
  let w := xorFill buf 0x36 64 w
  let w := CU.copy (buf + 64) msg mlen w
  let inner := sc + 128 + mlen + 64 + 64
  let w := Sha2.sha256Raw buf (64 + mlen) inner w
  -- outer: (K ^ opad) || inner
  let w := CU.copy buf kb 64 w
  let w := xorFill buf 0x5c 64 w
  let w := CU.copy (buf + 64) inner 32 w
  Sha2.sha256Raw buf 96 out w

def extract (salt slen ikm ilen prk sc w : UInt64) : UInt64 := hmac salt slen ikm ilen prk sc w

/-- T(i) = HMAC(prk, T(i-1) || info || i); writes `len` bytes to out -/
partial def expandLoop (prk info ilen out len i tprev sc w : UInt64) : UInt64 :=
  if len == 0 then w else
    let m := sc + 4096
    let tl := if i == 1 then 0 else 32
    let w := CU.copy m tprev tl w
    let w := CU.copy (m + tl) info ilen w
    let w := store8 (m + tl + ilen) i w
    let t := sc + 8192 + 32 * (i &&& 1)
    let w := hmac prk 32 m (tl + ilen + 1) t sc w
    let n := if len < 32 then len else 32
    let w := CU.copy out t n w
    expandLoop prk info ilen (out + n) (len - n) (i + 1) t sc w

def expand (prk info ilen out len sc w : UInt64) : UInt64 := expandLoop prk info ilen out len 1 0 sc w

/-- HKDF-Expand-Label(secret, "tls13 " ++ label, ctx[clen], len) → out -/
def expandLabel (secret : UInt64) (label : @& String) (ctx clen out len sc w : UInt64) : UInt64 :=
  let info := sc + 12288
  let ll := strLen label
  let w := store8 info (len >>> 8) w
  let w := store8 (info + 1) (len &&& 255) w
  let w := store8 (info + 2) (6 + ll) w
  let w := CU.copy (info + 3) (strData "tls13 ") 6 w
  let w := CU.copy (info + 9) (strData label) ll w
  let w := store8 (info + 9 + ll) clen w
  let w := CU.copy (info + 10 + ll) ctx clen w
  expand secret info (10 + ll + clen) out len sc w
end Hk
