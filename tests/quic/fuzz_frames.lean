/-! Robustness: feed random and structure-aware corrupted QUIC frame payloads (all three packet
    number spaces) and raw datagrams to the client's parsers. Must neither crash nor hang.
    stdin: records [len u16 LE][bytes]. -/
open LSC PP QC in
partial def fz (c p endp k w : UInt64) : UInt64 :=
  if p + 2 > endp then after w k else
    let n := load16 p w
    let d := p + 2
    let buf := c + RXD + 4096
    let w := CU.copy buf d n n
    let s := k % 3
    let r := frames c s buf (buf + n) 0 w
    -- the same bytes as a raw datagram (header parsing + AEAD rejection path)
    let w := CU.copy buf d n r
    let w := datagram c buf (buf + n) w
    let w := st c F_CLOSED 0 w
    fz c (d + n) endp (k + 1) w

open LSC PP QC in
def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 16777216 w
  let n := CU.readAll inp 0 inp
  let c := CU.mmap REGION n
  let w := st c F_STATE 2 c
  let w := st c (F_PN + 16) 5000 w
  let w := st c F_DCL 8 w
  let w := st c F_SCL 8 w
  let w := Q.initialKeys (c + A_DCID) 8 (c + KS 0) (c + KS 0 + 0x500) (c + SC) w
  let k := fz c inp (inp + n) 0 w
  let w := writeStr 1 "fuzz_cases=" k
  let w := printU64 k w
  after (writeStr 1 " crashed=0\n" w) 0
