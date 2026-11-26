open LSC in
partial def pattern (p i n w : UInt64) : UInt64 :=
  if i == n then w else pattern p (i + 1) n (store8 (p + i) ((i * 31 + 7) &&& 255) w)

open LSC in
partial def setPtrs (arr base stride i w : UInt64) : UInt64 :=
  if i == 8 then w else setPtrs arr base stride (i + 1) (store64 (arr + 8 * i) (base + stride * i) w)

open LSC CU in
partial def printOuts (out i w : UInt64) : UInt64 :=
  if i == 8 then w else printOuts out (i + 1) (printHex "" (out + 32 * i) 32 w)

open LSC PP Sha2x8 in
/-- for each length in the list: 8 messages (lane i starts at buf + 7 i), print 8 digests -/
partial def runLens (buf ws srcs dsts out lens k w : UInt64) : UInt64 :=
  if k == 0 then w else
    let len := load64 lens w
    let w := sha256x8Raw srcs len dsts ws len
    let w := printOuts out 0 w
    runLens buf ws srcs dsts out (lens + 8) (k - 1) w

open LSC PP in
def lsc_main (w : UInt64) : UInt64 :=
  let mem := mmapPrivate 4194304 w
  let buf := mem
  let w := pattern buf 0 200000 mem
  let ws := mem + 262144
  let srcs := mem + 270336
  let dsts := srcs + 64
  let out := srcs + 128
  let lens := srcs + 512
  let w := setPtrs srcs buf 7 0 w
  let w := setPtrs dsts out 32 0 w
  let w := store64 lens 0 w
  let w := store64 (lens + 8) 1 w
  let w := store64 (lens + 16) 55 w
  let w := store64 (lens + 24) 56 w
  let w := store64 (lens + 32) 63 w
  let w := store64 (lens + 40) 64 w
  let w := store64 (lens + 48) 65 w
  let w := store64 (lens + 56) 119 w
  let w := store64 (lens + 64) 120 w
  let w := store64 (lens + 72) 1000 w
  let w := store64 (lens + 80) 100000 w
  after (runLens buf ws srcs dsts out lens 11 w) 0
