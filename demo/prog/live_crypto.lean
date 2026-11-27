/-! Live demo: P1 crypto (pure Lean via lsc) in timed batches, one line per batch.
    stdin: 8 u64 config words, then (kinds 3/4) one ed25519 record at offset 64:
      u64 msglen | seed[32] | pk[32] | sig[64] | msg   (same layout as tests/crypto/ed_vectors.lean)
    config: kind len reps n_batches cpu
      kind 0 sha256 auto     (reps x len bytes)        CR <k> <bytes> <ns> 1 <digest hex>
      kind 1 sha256 AVX2 8-way (reps x 8 lanes x len)  CR <k> <bytes> <ns> 1 <lane0 digest hex>
      kind 2 sha512 scalar                               CR <k> <bytes> <ns> 1 <digest hex>
      kind 3 ed25519 verify  (reps verifies)             CR <k> <ops> <ns> <n_valid> -
      kind 4 ed25519 sign    (reps signs)                CR <k> <ops> <ns> 1 <signature hex>
      kind 5 sha256 forced scalar                        CR <k> <bytes> <ns> 1 <digest hex>
      kind 6 sha256 forced SHA-NI                        CR <k> <bytes> <ns> 1 <digest hex>
      kind 7 CPU feature probe (one batch)               CR <k> <feature mask> <ns> 1 - -/
namespace Live
open LSC PP CU

partial def setPtrs (arr base stride i w : UInt64) : UInt64 :=
  if i == 8 then w else setPtrs arr base stride (i + 1) (store64 (arr + 8 * i) (base + stride * i) w)

partial def repHash (kind src len out reps w : UInt64) : UInt64 :=
  if reps == 0 then w else
    let w := if kind == 0 then Sha2.sha256Raw src len out w
      else if kind == 5 then Sha2.sha256RawMode 1 src len out w
      else if kind == 6 then Sha2.sha256RawMode 2 src len out w
      else Sha2.sha512Raw src len out w
    repHash kind src len out (reps - 1) w

partial def repX8 (srcs len dsts ws reps w : UInt64) : UInt64 :=
  if reps == 0 then w else repX8 srcs len dsts ws (reps - 1) (Sha2x8.sha256x8Raw srcs len dsts ws w)

partial def repV (pk msg len sig buf k acc w : UInt64) : UInt64 :=
  if k == 0 then after w acc else
    let m := arenaMark w
    let v := Ed.verify pk msg len sig buf m
    repV pk msg len sig buf (k - 1) (acc + v) (arenaReset m v)

partial def repS (seed pk msg len sig buf k w : UInt64) : UInt64 :=
  if k == 0 then w else
    let m := arenaMark w
    let v := Ed.sign seed pk msg len sig buf m
    repS seed pk msg len sig buf (k - 1) (arenaReset m v)

/-- run one batch; returns (via memory at `res`) units and ok, returns token -/
def batch (kind len reps mem srcs dsts ws out rcd work res w : UInt64) : UInt64 :=
  if kind == 7 then
    let w := store64 res (Cpu.features w) w
    store64 (res + 8) 1 w
  else if kind == 3 then
    let ml := load64 rcd w
    let okc := repV (rcd + 40) (rcd + 136) ml (rcd + 72) work reps 0 ml
    let w := store64 res reps okc
    store64 (res + 8) okc w
  else if kind == 4 then
    let ml := load64 rcd w
    let w := repS (rcd + 8) (rcd + 40) (rcd + 136) ml out work reps ml
    let w := store64 res reps w
    store64 (res + 8) 1 w
  else if kind == 1 then
    let w := repX8 srcs len dsts ws reps w
    let w := store64 res (8 * len * reps) w
    store64 (res + 8) 1 w
  else
    let w := repHash kind mem len out reps w
    let w := store64 res (len * reps) w
    store64 (res + 8) 1 w

partial def loop (kind len reps mem srcs dsts ws out rcd work res buf k nb w : UInt64) : UInt64 :=
  if k == nb then w else
  let t0 := nowNs w
  let w := batch kind len reps mem srcs dsts ws out rcd work res t0
  let t1 := nowNs w
  let u := load64 res t1
  let ok := load64 (res + 8) u
  let p := putS buf 0 "CR " ok
  let p := putU buf p k p
  let p := putC buf p 32 p
  let p := putU buf p u p
  let p := putC buf p 32 p
  let p := putU buf p (t1 - t0) p
  let p := putC buf p 32 p
  let p := putU buf p ok p
  let p := putC buf p 32 p
  let p := if kind == 3 || kind == 7 then putC buf p 45 p
    else putHex buf p out (if kind == 2 then 64 else if kind == 4 then 64 else 32) p
  let p := putC buf p 10 p
  let w := flush buf p p
  loop kind len reps mem srcs dsts ws out rcd work res buf (k + 1) nb w

end Live

open LSC PP CU Live in
def lsc_main (w : UInt64) : UInt64 :=
  let inp := mmapPrivate 1048576 w
  let r := rdAll inp 0 inp
  let kind := load64 inp r
  let len := load64 (inp + 8) kind
  let reps := load64 (inp + 16) len
  let nb := load64 (inp + 24) reps
  let cpu := load64 (inp + 32) nb
  let rcd := inp + 64
  let memsz := (if kind == 1 then 8 * len else len) + 1048576
  let mem := mmapPrivate memsz cpu
  let w := fill mem 0x5a (memsz - 1048576) mem
  let ws := mem + memsz - 1048576
  let srcs := ws + 16384
  let dsts := srcs + 64
  let out := srcs + 128
  let res := srcs + 1024
  let work := srcs + 8192
  let buf := srcs + 65536
  let w := setPtrs srcs mem len 0 w
  let w := setPtrs dsts out 32 0 w
  let w := pinCpu cpu w
  after (loop kind len reps mem srcs dsts ws out rcd work res buf 0 nb w) 0
