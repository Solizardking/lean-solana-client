/-! AES-128 / AES-128-GCM vectors from stdin: records [key 16][iv 12][alen u64][plen u64][aad][pt].
    Prints ECB(key, first 16 bytes of the record's key||iv||... region = pt block 0 if plen ≥ 16),
    seal output, open result, and tampered-tag/ciphertext/aad rejection. -/
open LSC PP in
partial def runG (p endp ctx work w : UInt64) : UInt64 :=
  if p >= endp then w else
    let key := p
    let iv := p + 16
    let alen := load64 (p + 28) w
    let n := load64 (p + 36) alen
    let aad := p + 44
    let pt := aad + alen
    let w := Aes.gcmInit ctx key n
    let w := if n >= 16 then CU.printHex "ecb=" work 16 (Aes.block ctx pt work w) else writeStr 1 "ecb=*\n" w
    let out := work + 64
    let w := Aes.gcmSeal ctx iv aad alen pt n out w
    let w := CU.printHex "seal=" out (n + 16) w
    let dec := out + n + 64
    let ok := Aes.gcmOpen ctx iv aad alen out n dec w
    let same := CU.ctEq dec pt n ok
    let w := CU.flipBit (out + n) 1 same
    let r1 := Aes.gcmOpen ctx iv aad alen out n dec w
    let w := CU.flipBit (out + n) 1 r1
    let w := if n == 0 then w else CU.flipBit out 4 w
    let r2 := if n == 0 then after w 0 else Aes.gcmOpen ctx iv aad alen out n dec w
    let w := if n == 0 then after r2 w else CU.flipBit out 4 r2
    let w := if alen == 0 then w else CU.flipBit aad 2 w
    let r3 := if alen == 0 then after w 0 else Aes.gcmOpen ctx iv aad alen out n dec w
    let w := if alen == 0 then after r3 w else CU.flipBit aad 2 r3
    let w := writeStr 1 (if ok == 1 && same == 1 then "open=ok" else "open=FAIL") w
    let w := writeStr 1 (if r1 == 0 && r2 == 0 && r3 == 0 then " tamper=rejected\n" else " tamper=ACCEPTED\n") w
    runG (pt + n) endp ctx work w

open LSC PP in
def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 4194304 w
  let n := CU.readAll inp 0 inp
  let ctx := CU.mmap 4096 n
  let work := CU.mmap 1048576 ctx
  after (runG inp (inp + n) ctx work work) 0
