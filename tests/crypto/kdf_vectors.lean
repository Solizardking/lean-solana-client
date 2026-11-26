/-! HMAC-SHA256 / HKDF / X25519 vectors from stdin. Records start with a u64 tag:
    1 hmac: [klen][mlen][key][msg]           2 hkdf: [slen][ilen][nlen][L][salt][ikm][info]
    3 x25519: [k 32][u 32]                   4 x25519 iterate: [iters] (RFC 7748 §5.2)
    5 x25519 public key: [k 32] -/
open LSC PP in
partial def iter (k u t n w : UInt64) : UInt64 :=
  if n == 0 then w else
    let w := X25519.x25519 k u t w
    let w := CU.copy u k 32 w
    let w := CU.copy k t 32 w
    iter k u t (n - 1) w

open LSC PP in
partial def runK (p endp work sc w : UInt64) : UInt64 :=
  if p >= endp then w else
    let tag := load64 p w
    if tag == 1 then
      let kl := load64 (p + 8) tag
      let ml := load64 (p + 16) kl
      let w := Hk.hmac (p + 24) kl (p + 24 + kl) ml work sc ml
      let w := CU.printHex "hmac=" work 32 w
      runK (p + 24 + kl + ml) endp work sc w
    else if tag == 2 then
      let sl := load64 (p + 8) tag
      let il := load64 (p + 16) sl
      let nl := load64 (p + 24) il
      let l := load64 (p + 32) nl
      let salt := p + 40
      let ikm := salt + sl
      let info := ikm + il
      let w := Hk.extract salt sl ikm il work sc l
      let w := CU.printHex "prk=" work 32 w
      let w := Hk.expand work info nl (work + 64) l sc w
      let w := CU.printHex "okm=" (work + 64) l w
      runK (info + nl) endp work sc w
    else if tag == 3 then
      let w := X25519.x25519 (p + 8) (p + 40) work tag
      let w := CU.printHex "x25519=" work 32 w
      runK (p + 72) endp work sc w
    else if tag == 4 then
      let n := load64 (p + 8) tag
      let k := work
      let u := work + 32
      let w := CU.zero k 64 n
      let w := store8 k 9 w
      let w := store8 u 9 w
      let w := iter k u (work + 64) n w
      let w := CU.printHex "iter=" k 32 w
      runK (p + 16) endp work sc w
    else
      let w := X25519.publicKey (p + 8) work tag
      let w := CU.printHex "pub=" work 32 w
      runK (p + 40) endp work sc w

open LSC PP in
def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 4194304 w
  let n := CU.readAll inp 0 inp
  let work := CU.mmap 65536 n
  let sc := CU.mmap 65536 work
  after (runK inp (inp + n) work sc sc) 0
