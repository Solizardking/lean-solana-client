/-! Live demo: the Phase-0 futex/shmem SPSC ring (prog/pp_lib.lean, cached indices) run in
    batches forever, one machine-readable line per batch on stdout.
    stdin config (little-endian u64): kind(0=pingpong,1=stream) spin fx n_per_batch n_batches cpuA cpuB
    PP <batch> <n> <ns> <ticks> <bad> <max_ticks> [ <ticks>:<count>]...   (exact per-RTT TSC histogram)
    ST <batch> <n> <ns> <ok>                                               (n msgs one way, checksum) -/
namespace Live
open LSC PP

def FB : UInt64 := 262143         -- fine histogram: 1 TSC tick per bucket (~100 µs at 2.6 GHz), last = overflow

partial def pingB (a b spin fx fh mx i n bad w : UInt64) : UInt64 :=
  if i == n then after w bad else
  let t0 := rdtsc w
  let w1 := push a i fx t0
  let v := pop b spin fx w1 0
  let t1 := rdtsc v
  let d := t1 - t0
  let bk := if d > FB then FB else d
  let addr := fh + (bk <<< 3)
  let c := load64 addr t1
  let w2 := store64 addr (c + 1) c
  let m := load64 mx w2
  let w3 := if d > m then store64 mx d m else m
  pingB a b spin fx fh mx (i + 1) n (if v == i then bad else bad + 1) w3

/-- append " tick:count" for every non-zero bucket and zero it; returns new pos -/
partial def dump (fh buf pos i w : UInt64) : UInt64 :=
  if i > FB then after w pos else
  let c := load64 (fh + (i <<< 3)) w
  if c == 0 then dump fh buf pos (i + 1) c else
    let p := putC buf pos 32 c
    let p := putU buf p i p
    let p := putC buf p 58 p
    let p := putU buf p c p
    dump fh buf p (i + 1) (store64 (fh + (i <<< 3)) 0 p)

def spawnL (kind a b spin fx cb w : UInt64) : UInt64 :=
  let pid := syscall6 56 17 0 0 0 0 0 w             -- clone(SIGCHLD) == fork
  if pid == 0 then
    let t := syscall6 157 1 9 0 0 0 0 pid           -- prctl(PR_SET_PDEATHSIG, SIGKILL)
    let t := pinCpu cb t
    let r := if kind == 0 then echo a b spin fx t else push b (sink a spin fx 0 t) fx t
    syscall6 231 0 0 0 0 0 0 r
  else pid

partial def pingBatches (a b spin fx fh mx buf n k nb w : UInt64) : UInt64 :=
  if k == nb then w else
  let w := store64 mx 0 w
  let ns0 := nowNs w
  let tk0 := rdtsc ns0
  let bad := pingB a b spin fx fh mx 0 n 0 tk0
  let tk1 := rdtsc bad
  let ns1 := nowNs tk1
  let m := load64 mx ns1
  let p := putS buf 0 "PP " m
  let p := putU buf p k p
  let p := putC buf p 32 p
  let p := putU buf p n p
  let p := putC buf p 32 p
  let p := putU buf p (ns1 - ns0) p
  let p := putC buf p 32 p
  let p := putU buf p (tk1 - tk0) p
  let p := putC buf p 32 p
  let p := putU buf p bad p
  let p := putC buf p 32 p
  let p := putU buf p m p
  let p := dump fh buf p 0 p
  let p := putC buf p 10 p
  let w := flush buf p p
  pingBatches a b spin fx fh mx buf n (k + 1) nb w

def resetRing (r w : UInt64) : UInt64 :=
  let w := store64 (r + HEAD) 0 w
  let w := store64 (r + TAIL) 0 w
  let w := store64 (r + WAIT) 0 w
  let w := store64 (r + PCACHE) 0 w
  store64 (r + CCACHE) 0 w

partial def streamBatches (a b spin fx cb buf n k nb w : UInt64) : UInt64 :=
  if k == nb then w else
  let w := resetRing a w
  let w := resetRing b w
  let pid := spawnL 1 a b spin fx cb w
  let ns0 := nowNs pid
  let w1 := feed a fx 0 n ns0
  let w2 := push a STOP fx w1
  let sum := pop b spin fx w2 0
  let ns1 := nowNs sum
  let w3 := reap pid ns1
  let ok := if sum == n * (n - 1) / 2 then 1 else 0
  let p := putS buf 0 "ST " w3
  let p := putU buf p k p
  let p := putC buf p 32 p
  let p := putU buf p n p
  let p := putC buf p 32 p
  let p := putU buf p (ns1 - ns0) p
  let p := putC buf p 32 p
  let p := putU buf p ok p
  let p := putC buf p 10 p
  let w := flush buf p p
  streamBatches a b spin fx cb buf n (k + 1) nb w

end Live

open LSC PP Live in
def lsc_main (w : UInt64) : UInt64 :=
  let cfg := mmapPrivate 4096 w
  let r := rdAll cfg 0 cfg
  let kind := load64 cfg r
  let spin := load64 (cfg + 8) kind
  let fx := load64 (cfg + 16) spin
  let n := load64 (cfg + 24) fx
  let nb := load64 (cfg + 32) n
  let ca := load64 (cfg + 40) nb
  let cb := load64 (cfg + 48) ca
  let shm := mmapShared 262144 cb
  let a := shm
  let b := shm + 65536
  let buf := mmapPrivate 2097152 shm
  if kind == 0 then
    let fh := mmapPrivate ((FB + 1) <<< 3) buf
    let mx := buf + 2097152 - 64
    let pid := spawnL 0 a b spin fx cb fh
    let w0 := pinCpu ca pid
    let w1 := pingB a b spin fx fh mx 0 20000 0 w0     -- warm-up (discarded)
    let w2 := after (dump fh buf 0 0 w1) w1
    let w3 := pingBatches a b spin fx fh mx buf n 0 nb w2
    let w4 := push a STOP fx w3
    after (reap pid w4) 0
  else
    let w0 := pinCpu ca buf
    after (streamBatches a b spin fx cb buf n 0 nb w0) 0
