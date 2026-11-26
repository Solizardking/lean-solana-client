/-! ed25519 sign/verify throughput. stdin: one record as in tests/crypto/ed_vectors.lean. -/
open LSC PP in
partial def readAll (buf off w : UInt64) : UInt64 :=
  let n := syscall6 0 0 (buf + off) 65536 0 0 0 w
  if n == 0 || n > 0x7fffffffffffffff then after n off else readAll buf (off + n) n

open LSC CU Ed in
partial def benchV (pk msg len sig buf k acc w : UInt64) : UInt64 :=
  if k == 0 then after w acc else
    let m := arenaMark w
    let v := verify pk msg len sig buf m
    benchV pk msg len sig buf (k - 1) (acc + v) (arenaReset m v)

open LSC CU Ed in
partial def benchS (seed pk msg len sig buf k w : UInt64) : UInt64 :=
  if k == 0 then w else
    let m := arenaMark w
    let v := sign seed pk msg len sig buf m
    benchS seed pk msg len sig buf (k - 1) (arenaReset m v)

open LSC PP CU Ed in
def lsc_main (w : UInt64) : UInt64 :=
  let inp := mmapPrivate 1048576 w
  let n := readAll inp 0 inp
  let work := mmapPrivate 1048576 n
  let len := load64 inp work
  let seed := inp + 8
  let pk := inp + 40
  let sig := inp + 72
  let msg := inp + 136
  let w := pinCpu 2 len
  -- bytes allocated by one verify / one sign (arena high-water per op)
  let m0 := arenaMark w
  let v := verify pk msg len sig work m0
  let m1 := arenaMark v
  let w := arenaReset m0 m1
  let s := sign seed pk msg len (work + 2048) work w
  let m2 := arenaMark s
  let w := arenaReset m0 m2
  let nV : UInt64 := 2000
  let nS : UInt64 := 2000
  let t0 := nowNs w
  let okc := benchV pk msg len sig work nV 0 t0
  let t1 := nowNs okc
  let w := benchS seed pk msg len (work + 2048) work nS t1
  let t2 := nowNs w
  let w := writeStr 1 "ed25519 verify/s=" t2
  let w := printU64 (nV * 1000000000 / (t1 - t0)) w
  let w := writeStr 1 " sign/s=" w
  let w := printU64 (nS * 1000000000 / (t2 - t1)) w
  let w := writeStr 1 " verified_ok=" w
  let w := printU64 okc w
  let w := writeStr 1 " arena_bytes_per_verify=" w
  let w := printU64 (m1 - m0) w
  let w := writeStr 1 " per_sign=" w
  let w := printU64 (m2 - m0) w
  let w := writeStr 1 "\n" w
  after w 0
