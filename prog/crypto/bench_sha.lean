open LSC PP Sha2 CU in
partial def rep256 (buf n out k w : UInt64) : UInt64 :=
  if k == 0 then w else rep256 buf n out (k - 1) (sha256Raw buf n out w)
open LSC PP Sha2 CU in
partial def rep512 (buf n out k w : UInt64) : UInt64 :=
  if k == 0 then w else rep512 buf n out (k - 1) (sha512Raw buf n out w)

open LSC PP Sha2 CU in
/-- MB/s (10^6 bytes/s) ×10 for `k` hashes of `n` bytes -/
def mbps10 (bytes ns : UInt64) : UInt64 := bytes * 10000 / ns   -- bytes/ns*1e3 = MB/s; ×10

open LSC PP Sha2 CU in
def lsc_main (w : UInt64) : UInt64 :=
  let n : UInt64 := 16777216
  let buf := mmapPrivate n w
  let w := fill buf 0x5a n buf
  let out := globals w + 32768
  let w := pinCpu 2 w
  let t0 := nowNs w
  let w := rep256 buf n out 4 t0
  let t1 := nowNs w
  let w := rep512 buf n out 4 t1
  let t2 := nowNs w
  let w := writeStr 1 "sha256 64MiB MB/s=" t2
  let w := printDec1 (mbps10 (4 * n) (t1 - t0)) w
  let w := writeStr 1 "\nsha512 64MiB MB/s=" w
  let w := printDec1 (mbps10 (4 * n) (t2 - t1)) w
  let w := writeStr 1 "\n" w
  after w 0
