/-! RFC 8032 §7.1 vectors from stdin: records [len u64][seed 32][pk 32][sig 64][msg len]. -/
open LSC PP in
partial def readAll (buf off w : UInt64) : UInt64 :=
  let n := syscall6 0 0 (buf + off) 65536 0 0 0 w
  if n == 0 || n > 0x7fffffffffffffff then after n off else readAll buf (off + n) n

open LSC in
partial def eqBytes (a b n w : UInt64) : UInt64 :=
  if n == 0 then after w 1 else
    let x := load8 a w
    let y := load8 b x
    if x != y then after y 0 else eqBytes (a + 1) (b + 1) (n - 1) y

open LSC in
def flipBit (p bit w : UInt64) : UInt64 :=
  let x := load8 p w
  store8 p (x ^^^ bit) x

open LSC in
def okStr (b : UInt64) : String := if b == 1 then "ok" else "FAIL"
open LSC in
def rejStr (b : UInt64) : String := if b == 0 then "rejected" else "ACCEPTED(FAIL)"

open LSC PP Ed in
partial def run (p endp work idx w : UInt64) : UInt64 :=
  if p >= endp then w else
    let len := load64 p w
    let seed := p + 8
    let pk := p + 40
    let sig := p + 72
    let msg := p + 136
    let mypk := work
    let mysig := work + 64
    let tsig := work + 128
    let buf := work + 256
    let w := publicKey seed mypk len
    let okPk := eqBytes mypk pk 32 w
    let w := sign seed pk msg len mysig buf okPk
    let okSig := eqBytes mysig sig 64 w
    let v := verify pk msg len sig buf okSig
    -- tampered R, tampered S, tampered message
    let w := Sha2.copyBytes tsig sig 64 v
    let w := flipBit tsig 1 w
    let vR := verify pk msg len tsig buf w
    let w := flipBit tsig 1 vR
    let w := flipBit (tsig + 40) 0x10 w
    let vS := verify pk msg len tsig buf w
    let w := flipBit msg 0x80 vS
    let vM := if len == 0 then after w 0 else verify pk msg len sig buf w
    let w := flipBit msg 0x80 vM
    let w := writeStr 1 "vector " w
    let w := printU64 idx w
    let w := writeStr 1 " pubkey=" w
    let w := writeStr 1 (okStr okPk) w
    let w := writeStr 1 " sign=" w
    let w := writeStr 1 (okStr okSig) w
    let w := writeStr 1 " verify=" w
    let w := writeStr 1 (okStr v) w
    let w := writeStr 1 " tamperR=" w
    let w := writeStr 1 (rejStr vR) w
    let w := writeStr 1 " tamperS=" w
    let w := writeStr 1 (rejStr vS) w
    let w := writeStr 1 " tamperMsg=" w
    let w := writeStr 1 (if len == 0 then "n/a" else rejStr vM) w
    let w := writeStr 1 "\n" w
    run (msg + len) endp work (idx + 1) w

open LSC PP in
def lsc_main (w : UInt64) : UInt64 :=
  let inp := mmapPrivate 1048576 w
  let n := readAll inp 0 inp
  let work := mmapPrivate 1048576 n
  after (run inp (inp + n) work 1 work) 0
