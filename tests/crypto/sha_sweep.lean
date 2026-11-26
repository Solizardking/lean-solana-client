open LSC Sha2 CU in
partial def sweep (buf out n lim w : UInt64) : UInt64 :=
  if n == lim then w else
    let w := sha256Raw buf n out w
    let w := printHex "" out 32 w
    let w := sha512Raw buf n out w
    let w := printHex "" out 64 w
    sweep buf out (n + 1) lim w

open LSC in
partial def pattern (p i n w : UInt64) : UInt64 :=
  if i == n then w else pattern p (i + 1) n (store8 (p + i) ((i * 31 + 7) &&& 255) w)

open LSC in
def lsc_main (w : UInt64) : UInt64 :=
  let buf := globals w + 40960
  let w := pattern buf 0 400 w
  after (sweep buf (globals w + 32768) 0 301 w) 0
