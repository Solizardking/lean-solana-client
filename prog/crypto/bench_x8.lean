open LSC in
partial def setPtrs (arr base stride i w : UInt64) : UInt64 :=
  if i == 8 then w else setPtrs arr base stride (i + 1) (store64 (arr + 8 * i) (base + stride * i) w)

open LSC PP Sha2 in
partial def scalar8 (base n out i w : UInt64) : UInt64 :=
  if i == 8 then w else scalar8 base n out (i + 1) (sha256Raw (base + n * i) n (out + 32 * i) w)

open LSC PP Sha2 Sha2x8 CU in
def lsc_main (w : UInt64) : UInt64 :=
  let n : UInt64 := 4194304                -- 8 messages x 4 MiB = 32 MiB per pass
  let mem := mmapPrivate (8 * n + 1048576) w
  let w := fill mem 0x5a (8 * n) mem
  let ws := mem + 8 * n
  let srcs := ws + 16384
  let dsts := srcs + 64
  let out := srcs + 128
  let out2 := srcs + 512
  let w := setPtrs srcs mem n 0 w
  let w := setPtrs dsts out 32 0 w
  let w := pinCpu 2 w
  let t0 := nowNs w
  let w := scalar8 mem n out2 0 t0
  let w := scalar8 mem n out2 0 w
  let t1 := nowNs w
  let w := sha256x8Raw srcs n dsts ws t1
  let w := sha256x8Raw srcs n dsts ws w
  let t2 := nowNs w
  let same := Sha2.copyBytes (out + 1024) out 0 t2   -- token only
  let w := writeStr 1 "sha256 scalar 8x4MiB MB/s=" same
  let w := printDec1 (16 * n * 10000 / (t1 - t0)) w
  let w := writeStr 1 " | sha256 AVX2 8-way MB/s=" w
  let w := printDec1 (16 * n * 10000 / (t2 - t1)) w
  let w := writeStr 1 "\n" w
  let w := printHex "scalar lane0 " out2 32 w
  let w := printHex "avx2   lane0 " out 32 w
  after w 0
