/-! Strict ed25519 verify: records [pk 32][sig 64][len u64][msg]; prints plain and strict results. -/
open LSC PP in
partial def runS (p endp buf w : UInt64) : UInt64 :=
  if p >= endp then w else
    let len := load64 (p + 96) w
    let msg := p + 104
    let a := Ed.verify p msg len (p + 32) buf len
    let b := Ed.verifyStrict p msg len (p + 32) buf a
    let w := writeStr 1 "plain=" b
    let w := printU64 a w
    let w := writeStr 1 " strict=" w
    let w := printU64 b w
    let w := writeStr 1 "\n" w
    runS (msg + len) endp buf w

open LSC PP in
def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 1048576 w
  let n := CU.readAll inp 0 inp
  let buf := CU.mmap 65536 n
  after (runS inp (inp + n) buf buf) 0
