/-! SHA-256 / SHA-512 (FIPS 180-4) on raw memory and on `ByteArray`. Pure Lean + lsc intrinsics.
    Scratch: a per-call region `sc` of 384 bytes ([0,64) state, [64,320) padding). -/
namespace Sha2
open LSC

partial def zero64 (p n w : UInt64) : UInt64 :=
  if n == 0 then w else zero64 (p + 8) (n - 8) (store64 p 0 w)

partial def copyBytes (dst src n w : UInt64) : UInt64 :=
  if n == 0 then w else
    let x := load8 src w
    copyBytes (dst + 1) (src + 1) (n - 1) (store8 dst x x)

partial def blocks256sc (st p n w : UInt64) : UInt64 :=
  if n < 64 then w else blocks256sc st (p + 64) (n - 64) (c256 st p w)

partial def blocks256ni (st p n w : UInt64) : UInt64 :=
  if n < 64 then w else blocks256ni st (p + 64) (n - 64) (Sha2Ni.c256ni st p w)

/-- SHA-256 block loop: SHA-NI when the CPU offers it (runtime-detected), scalar otherwise. -/
partial def blocks256 (st p n w : UInt64) : UInt64 :=
  if Cpu.hasSha w == 1 then blocks256ni st p n w else blocks256sc st p n w

/-- mode: 0 = auto, 1 = force scalar, 2 = force SHA-NI -/
partial def blocks256Mode (mode st p n w : UInt64) : UInt64 :=
  if mode == 1 then blocks256sc st p n w
  else if mode == 2 then blocks256ni st p n w
  else blocks256 st p n w

partial def blocks512 (st p n w : UInt64) : UInt64 :=
  if n < 128 then w else blocks512 st (p + 128) (n - 128) (c512 st p w)

def iv256 (st w : UInt64) : UInt64 :=
  let w := store32 st 0x6a09e667 w
  let w := store32 (st + 4) 0xbb67ae85 w
  let w := store32 (st + 8) 0x3c6ef372 w
  let w := store32 (st + 12) 0xa54ff53a w
  let w := store32 (st + 16) 0x510e527f w
  let w := store32 (st + 20) 0x9b05688c w
  let w := store32 (st + 24) 0x1f83d9ab w
  store32 (st + 28) 0x5be0cd19 w

def iv512 (st w : UInt64) : UInt64 :=
  let w := store64 st 0x6a09e667f3bcc908 w
  let w := store64 (st + 8) 0xbb67ae8584caa73b w
  let w := store64 (st + 16) 0x3c6ef372fe94f82b w
  let w := store64 (st + 24) 0xa54ff53a5f1d36f1 w
  let w := store64 (st + 32) 0x510e527fade682d1 w
  let w := store64 (st + 40) 0x9b05688c2b3e6c1f w
  let w := store64 (st + 48) 0x1f83d9abfb41bd6b w
  store64 (st + 56) 0x5be0cd19137e2179 w

partial def out32 (dst st i w : UInt64) : UInt64 :=
  if i == 8 then w else
    let x := load32 (st + 4 * i) w
    out32 dst st (i + 1) (store32 (dst + 4 * i) (bswap32 x.toUInt32).toUInt64 x)

partial def out64 (dst st i n w : UInt64) : UInt64 :=
  if i == n then w else
    let x := load64 (st + 8 * i) w
    out64 dst st (i + 1) n (store64 (dst + 8 * i) (bswap64 x) x)

/-- scratch region for one hash call (globals bss, single-threaded) -/
def scratch (w : UInt64) : UInt64 := globals w + 16384

/-- SHA-256 of `len` bytes at `src` → 32 bytes at `dst`. `mode`: 0 = auto-dispatch,
    1 = force the scalar path, 2 = force SHA-NI (tests use 1/2 to hold both paths to the
    same vectors; production code uses 0). -/
def sha256RawMode (mode src len dst w : UInt64) : UInt64 :=
  let sc := scratch w
  let st := sc
  let pad := sc + 64
  let w := iv256 st w
  let w := blocks256Mode mode st src len w
  let rem := len % 64
  let w := zero64 pad 128 w
  let w := copyBytes pad (src + (len - rem)) rem w
  let w := store8 (pad + rem) 0x80 w
  let tot : UInt64 := if rem < 56 then 64 else 128
  let w := store64 (pad + tot - 8) (bswap64 (len * 8)) w
  let w := blocks256Mode mode st pad tot w
  out32 dst st 0 w

/-- SHA-256 of `len` bytes at `src` → 32 bytes at `dst` (auto-dispatch). -/
def sha256Raw (src len dst w : UInt64) : UInt64 := sha256RawMode 0 src len dst w

/-- SHA-512 of `len` bytes at `src` → 64 bytes at `dst` (len < 2^61). -/
def sha512Raw (src len dst w : UInt64) : UInt64 :=
  let sc := scratch w
  let st := sc
  let pad := sc + 64
  let w := iv512 st w
  let w := blocks512 st src len w
  let rem := len % 128
  let w := zero64 pad 256 w
  let w := copyBytes pad (src + (len - rem)) rem w
  let w := store8 (pad + rem) 0x80 w
  let tot : UInt64 := if rem < 112 then 128 else 256
  let w := store64 (pad + tot - 8) (bswap64 (len * 8)) w
  let w := blocks512 st pad tot w
  out64 dst st 0 8 w

def sha256 (b : @& ByteArray) (w : UInt64) : ByteArray :=
  let p := bytesPtr b w
  let out := bytesAlloc 32 p
  let q := bytesPtr out p
  afterBytes (sha256Raw p b.usize.toUInt64 q q) out

def sha512 (b : @& ByteArray) (w : UInt64) : ByteArray :=
  let p := bytesPtr b w
  let out := bytesAlloc 64 p
  let q := bytesPtr out p
  afterBytes (sha512Raw p b.usize.toUInt64 q q) out
end Sha2
