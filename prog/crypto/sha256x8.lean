/-! 8-way multi-buffer SHA-256 (AVX2): hashes 8 equal-length messages at once.
    Workspace `ws` (8 KiB, caller-provided): [0,2048) W rows, [2048,4096) K rows,
    [4096,4352) state rows, [4352,5376) 8 padding blocks of 128 B, [5376,5440) pad pointers. -/
namespace Sha2x8
open LSC

/-- W rows 0..15 from 8 messages: lane i word t = big-endian u32 at (src_i + off + 4t) -/
partial def loadLane (srcs off wb lane t w : UInt64) : UInt64 :=
  if t == 16 then w else
    let p := load64 (srcs + 8 * lane) w
    let x := load32 (p + off + 4 * t) p
    loadLane srcs off wb lane (t + 1) (store32 (wb + 32 * t + 4 * lane) (bswap32 x.toUInt32).toUInt64 x)

partial def loadW (srcs off wb lane w : UInt64) : UInt64 :=
  if lane == 8 then w else loadW srcs off wb (lane + 1) (loadLane srcs off wb lane 0 w)

partial def blocks (srcs off len ws w : UInt64) : UInt64 :=
  if off + 64 > len then w else
    let w := loadW srcs off ws 0 w
    blocks srcs (off + 64) len ws (compress (ws + 4096) ws (ws + 2048) w)

def ivRow (st i v w : UInt64) : UInt64 :=
  let w := store32 (st + 32 * i) v w
  let w := vbcast32 12 (st + 32 * i) w
  vstore 12 (st + 32 * i) w

partial def pads (srcs len ws lane w : UInt64) : UInt64 :=
  if lane == 8 then w else
    let pad := ws + 4352 + 128 * lane
    let rem := len % 64
    let src := load64 (srcs + 8 * lane) w
    let w := Sha2.zero64 pad 128 src
    let w := Sha2.copyBytes pad (src + (len - rem)) rem w
    let w := store8 (pad + rem) 0x80 w
    let tot : UInt64 := if rem < 56 then 64 else 128
    let w := store64 (pad + tot - 8) (bswap64 (len * 8)) w
    let w := store64 (ws + 5376 + 8 * lane) pad w
    pads srcs len ws (lane + 1) w

partial def outLane (dsts st lane i w : UInt64) : UInt64 :=
  if i == 8 then w else
    let d := load64 (dsts + 8 * lane) w
    let x := load32 (st + 32 * i + 4 * lane) d
    outLane dsts st lane (i + 1) (store32 (d + 4 * i) (bswap32 x.toUInt32).toUInt64 x)

partial def outAll (dsts st lane w : UInt64) : UInt64 :=
  if lane == 8 then w else outAll dsts st (lane + 1) (outLane dsts st lane 0 w)

/-- SHA-256 of 8 messages of `len` bytes: `srcs`/`dsts` point to 8 pointers each. -/
def sha256x8Raw (srcs len dsts ws w : UInt64) : UInt64 :=
  let st := ws + 4096
  let w := initK (ws + 2048) w
  let w := ivRow st 0 0x6a09e667 w
  let w := ivRow st 1 0xbb67ae85 w
  let w := ivRow st 2 0x3c6ef372 w
  let w := ivRow st 3 0xa54ff53a w
  let w := ivRow st 4 0x510e527f w
  let w := ivRow st 5 0x9b05688c w
  let w := ivRow st 6 0x1f83d9ab w
  let w := ivRow st 7 0x5be0cd19 w
  let w := blocks srcs 0 len ws w
  let w := pads srcs len ws 0 w
  let tot : UInt64 := if len % 64 < 56 then 64 else 128
  let w := blocks (ws + 5376) 0 tot ws w
  outAll dsts st 0 w
end Sha2x8
