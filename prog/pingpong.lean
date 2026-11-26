/-! Phase-0 spike: two processes (clone), shared mmap, two SPSC rings (atomics on x86 TSO + mfence),
    futex wait/wake when empty. Pure Lean + lsc intrinsics. -/
namespace PP

def HEAD : UInt64 := 0
def TAIL : UInt64 := 128
def WAIT : UInt64 := 256
def SLOTS : UInt64 := 512
def CAP : UInt64 := 1024
def MASK : UInt64 := 1023
def STOP : UInt64 := 0xFFFFFFFFFFFFFFFF
def NB : UInt64 := 1048575       -- histogram buckets of 1 TSC tick; last = overflow

-- ── output ────────────────────────────────────────────────────────────────
partial def digits (buf n pos w : UInt64) : UInt64 :=
  let p := pos - 1
  let w1 := store8 (buf + p) (48 + n % 10) w
  if n / 10 == 0 then after w1 p else digits buf (n / 10) p w1

def printU64 (n w : UInt64) : UInt64 :=
  let buf := globals w + 8192
  let p := digits buf n 32 w
  syscall6 1 1 (buf + p) (32 - p) 0 0 0 p

/-- print n/10 with one decimal: "123.4" -/
def printDec1 (n w : UInt64) : UInt64 :=
  let w1 := printU64 (n / 10) w
  let w2 := writeStr 1 "." w1
  printU64 (n % 10) w2

-- ── syscalls ──────────────────────────────────────────────────────────────
def mmapShared (sz w : UInt64) : UInt64 := syscall6 9 0 sz 3 0x21 STOP 0 w   -- MAP_SHARED|MAP_ANONYMOUS
def mmapPrivate (sz w : UInt64) : UInt64 := syscall6 9 0 sz 3 0x22 STOP 0 w
def pinCpu (cpu w : UInt64) : UInt64 :=
  let m := globals w + 4096
  let w1 := store64 m ((1 : UInt64) <<< cpu) w
  syscall6 203 0 8 m 0 0 0 w1                     -- sched_setaffinity(0, 8, &mask)
def nowNs (w : UInt64) : UInt64 :=
  let ts := globals w + 4160
  let r := syscall6 228 1 ts 0 0 0 0 w            -- clock_gettime(CLOCK_MONOTONIC)
  let s := load64 ts r
  let ns := load64 (ts + 8) s
  s * 1000000000 + ns

-- ── SPSC ring ─────────────────────────────────────────────────────────────
partial def waitSpace (r h w : UInt64) : UInt64 :=
  let t := load64 (r + TAIL) w
  if h - t < CAP then t else waitSpace r h (pause t)

def push (r v fx w : UInt64) : UInt64 :=
  let h := load64 (r + HEAD) w
  let w0 := waitSpace r h h
  let w1 := store64 (r + SLOTS + ((h &&& MASK) <<< 3)) v w0
  let w2 := store64 (r + HEAD) (h + 1) w1          -- TSO: plain store = release
  if fx == 0 then w2 else
    let w3 := mfence w2                              -- order head store before WAIT load (Dekker)
    let wt := load64 (r + WAIT) w3
    if wt == 0 then wt else futexWake (r + HEAD) 1 wt

/-- pop; spins `spin` times (forever if fx = 0) then futex-waits. Returns the value. -/
partial def pop (r spin fx w n : UInt64) : UInt64 :=
  let t := load64 (r + TAIL) w
  let h := load64 (r + HEAD) t
  if h != t then
    let v := load64 (r + SLOTS + ((t &&& MASK) <<< 3)) h
    after (store64 (r + TAIL) (t + 1) v) v
  else if fx == 0 || n < spin then
    pop r spin fx (pause h) (n + 1)
  else
    let w1 := store64 (r + WAIT) 1 h
    let w2 := mfence w1
    let h2 := load64 (r + HEAD) w2
    if h2 != t then pop r spin fx (store64 (r + WAIT) 0 h2) 0
    else
      let rc := futexWait (r + HEAD) (t &&& 0xFFFFFFFF) h2
      pop r spin fx (store64 (r + WAIT) 0 rc) 0

-- ── child bodies ──────────────────────────────────────────────────────────
partial def echo (a b spin fx w : UInt64) : UInt64 :=
  let v := pop a spin fx w 0
  if v == STOP then v else echo a b spin fx (push b v fx v)

partial def sink (a spin fx sum w : UInt64) : UInt64 :=
  let v := pop a spin fx w 0
  if v == STOP then sum else sink a spin fx (sum + v) v

-- ── parent loops ──────────────────────────────────────────────────────────
/-- returns number of mismatched replies -/
partial def pingLoop (a b spin fx hist i n bad w : UInt64) : UInt64 :=
  if i == n then after w bad else
  let t0 := rdtsc w
  let w1 := push a i fx t0
  let v := pop b spin fx w1 0
  let t1 := rdtsc v
  let d := t1 - t0
  let bk := if d > NB then NB else d
  let addr := hist + (bk <<< 3)
  let c := load64 addr t1
  let w2 := store64 addr (c + 1) c
  pingLoop a b spin fx hist (i + 1) n (if v == i then bad else bad + 1) w2

partial def feed (a fx i n w : UInt64) : UInt64 :=
  if i == n then w else feed a fx (i + 1) n (push a i fx w)

partial def pctl (hist target i acc w : UInt64) : UInt64 :=
  if i >= NB then NB else
  let c := load64 (hist + (i <<< 3)) w
  if acc + c >= target then i else pctl hist target (i + 1) (acc + c) c

partial def maxBucket (hist i w : UInt64) : UInt64 :=
  let c := load64 (hist + (i <<< 3)) w
  if c != 0 || i == 0 then i else maxBucket hist (i - 1) c

def CPU_A : UInt64 := 2
def CPU_B : UInt64 := 4

/-- kind 0: echo a→b ; kind 1: sink a, reply sum on b. (No closures in lsc yet.) -/
def spawn (kind a b spin fx w : UInt64) : UInt64 :=
  let pid := syscall6 56 17 0 0 0 0 0 w             -- clone(SIGCHLD) == fork
  if pid == 0 then
    let t := pinCpu CPU_B pid
    let r := if kind == 0 then echo a b spin fx t else push b (sink a spin fx 0 t) fx t
    syscall6 231 0 0 0 0 0 0 r                      -- child: exit_group(0)
  else pid

def reap (pid w : UInt64) : UInt64 := syscall6 61 pid 0 0 0 0 0 w   -- wait4

def printNs (label : String) (ticks totNs totTicks w : UInt64) : UInt64 :=
  let w1 := writeStr 1 label w
  printDec1 (ticks * totNs * 10 / totTicks) w1

def runPing (name : String) (spin fx n w : UInt64) : UInt64 :=
  let shm := mmapShared 262144 w
  let a := shm
  let b := shm + 65536
  let hist := mmapPrivate ((NB + 1) <<< 3) shm
  let pid := spawn 0 a b spin fx hist
  let w0 := pinCpu CPU_A pid
  let w1 := pingLoop a b spin fx hist 0 20000 0 w0      -- warm-up 20k (discarded)
  let hist2 := mmapPrivate ((NB + 1) <<< 3) w1           -- fresh zeroed histogram
  let ns0 := nowNs hist2
  let tk0 := rdtsc ns0
  let bad := pingLoop a b spin fx hist2 0 n 0 tk0
  let tk1 := rdtsc bad
  let ns1 := nowNs tk1
  let w2 := push a STOP fx ns1
  let w3 := reap pid w2
  let totNs := ns1 - ns0
  let totT := tk1 - tk0
  let p50 := pctl hist2 (n / 2) 0 0 w3
  let p99 := pctl hist2 (n * 99 / 100) 0 0 p50
  let p999 := pctl hist2 (n * 999 / 1000) 0 0 p99
  let mx := maxBucket hist2 NB p999
  let w4 := writeStr 1 name mx
  let w5 := printNs " rtt_p50_ns=" p50 totNs totT w4
  let w6 := printNs " p99_ns=" p99 totNs totT w5
  let w7 := printNs " p99.9_ns=" p999 totNs totT w6
  let w8 := printNs " max_ns=" mx totNs totT w7
  let w9 := writeStr 1 " roundtrips_per_s=" w8
  let w10 := printU64 (n * 1000000000 / totNs) w9
  let w11 := writeStr 1 " total_ms=" w10
  let w12 := printU64 (totNs / 1000000) w11
  let w13 := writeStr 1 " bad=" w12
  let w14 := printU64 bad w13
  writeStr 1 "\n" w14

def runStream (name : String) (spin fx n w : UInt64) : UInt64 :=
  let shm := mmapShared 262144 w
  let a := shm
  let b := shm + 65536
  let pid := spawn 1 a b spin fx shm
  let w0 := pinCpu CPU_A pid
  let ns0 := nowNs w0
  let w1 := feed a fx 0 n ns0
  let w2 := push a STOP fx w1
  let sum := pop b spin fx w2 0
  let ns1 := nowNs sum
  let w3 := reap pid ns1
  let totNs := ns1 - ns0
  let ok := sum == n * (n - 1) / 2
  let w4 := writeStr 1 name w3
  let w5 := writeStr 1 " msgs_per_s=" w4
  let w6 := printU64 (n * 1000000000 / totNs) w5
  let w7 := writeStr 1 " ns_per_msg=" w6
  let w8 := printDec1 (totNs * 10 / n) w7
  let w9 := writeStr 1 (if ok then " checksum=ok\n" else " checksum=BAD\n") w8
  w9

end PP
open PP

def lsc_main (w : UInt64) : UInt64 :=
  let n : UInt64 := 1000000
  let w1 := writeStr 1 "lsc phase0 futex-ring spike (pure Lean, own backend, no libc)\n" w
  let w2 := runPing "pingpong busy-poll        " 0 0 n w1
  let w3 := runPing "pingpong futex (spin=0)   " 0 1 n w2
  let w4 := runPing "pingpong hybrid (spin=4k) " 4096 1 n w3
  let w5 := runStream "stream 10M busy-poll       " 0 0 10000000 w4
  let w6 := runStream "stream 10M futex (spin=0)  " 0 1 10000000 w5
  let w7 := runStream "stream 10M hybrid (spin=4k)" 4096 1 10000000 w6
  after w7 0
