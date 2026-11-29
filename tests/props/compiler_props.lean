/-! Property/regression tests for two compiler bugs fixed in Phase 0.5:

    * d2d7444 / PHASE05.md §2 — syscall sites clobbered the caller's live
      (allocatable) registers; it crashed pingpong. Fix: syscall sites
      save/restore rdi, rsi, r8, r9 and r10.
    * 3228e73 — RA fix: "folded base stays live at tail stores". The
      register allocator's walk of a non-tail full application did not
      record the application's argument uses, so a base pointer whose
      only remaining uses were folded [base+K] loads/stores after a call
      could be considered dead and its register reused.

    Both are exercised as swept stresses in RA (default) mode; the runner
    also builds this file with --no-ra as a control. Pure computation:
    the only syscalls are mmap and a harmless getpid (39). -/

open LSC PP in
/-- xorshift64* step, deterministic -/
def xs (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

open LSC PP in
/-- small non-recursive helper, called non-tail (its result is used later) -/
def mix (x : UInt64) : UInt64 := (x ^^^ (x >>> 11)) * 0x9E3779B97F4A7C15 + 7

/- ── A. live values across syscalls ───────────────────────────────────
   Ten live values are carried across 500 getpid syscalls; a pure
   reference checksum (no syscalls) must match the syscall version. -/

open LSC PP in
partial def pureLoop (s a b c d e f g h i j n : UInt64) : UInt64 :=
  if n == 0 then a + b + c + d + e + f + g + h + i + j else
    let s := xs s
    pureLoop s (a + s) (b ^^^ (s >>> 3)) (c + (s <<< 1)) (d ^^^ s) (e + (s >>> 5))
      (f ^^^ (s <<< 2)) (g + (s >>> 7)) (h ^^^ (s <<< 4)) (i + (s >>> 9)) (j ^^^ s) (n - 1)

open LSC PP in
partial def sysLoop (s a b c d e f g h i j n w : UInt64) : UInt64 :=
  if n == 0 then after w (a + b + c + d + e + f + g + h + i + j) else
    let s := xs s
    let pid := syscall6 39 0 0 0 0 0 0 w
    let w := after pid pid
    sysLoop s (a + s) (b ^^^ (s >>> 3)) (c + (s <<< 1)) (d ^^^ s) (e + (s >>> 5))
      (f ^^^ (s <<< 2)) (g + (s >>> 7)) (h ^^^ (s <<< 4)) (i + (s >>> 9)) (j ^^^ s) (n - 1) w

/- ── B. folded-base stores across non-tail calls ──────────────────────
   Fill buf[i] via folded [buf + 8*i] stores, interleaving non-tail calls
   whose arguments are folded [buf + K] loads of earlier slots; then
   re-derive every slot from the PRNG and compare. -/

open LSC PP in
partial def fillLoop (buf s i w : UInt64) : UInt64 :=
  if i >= 4096 then after w w else
    let s := xs s
    let w := store64 (buf + 8 * i) s w
    let prev := load64 (buf + 8 * (i &&& 63)) w
    let t := mix prev
    let w := store64 (buf + 8 * (i &&& 63)) (prev + (t &&& 0)) w
    fillLoop buf s (i + 1) w

open LSC PP in
partial def verifyLoop (buf s i bad w : UInt64) : UInt64 :=
  if i >= 4096 then after w bad else
    let s := xs s
    let v := load64 (buf + 8 * i) w
    verifyLoop buf s (i + 1) (bad + (if v == s then 0 else 1)) v

open LSC PP in
def lsc_main (w : UInt64) : UInt64 :=
  let expect := pureLoop 0x123456789ABCDEF 1 2 3 4 5 6 7 8 9 10 500
  let got := sysLoop 0x123456789ABCDEF 1 2 3 4 5 6 7 8 9 10 500 w
  let badA := if got == expect then 0 else 1
  let w := writeStr 1 (if badA == 0 then "PASS " else "FAIL ") got
  let w := writeStr 1 "compiler live values survive 500 syscalls (10 live regs, RA)\n" w
  let buf := CU.mmap 65536 w
  let w := fillLoop buf 0x9E3779B97F4A7C15 0 buf
  let badB := verifyLoop buf 0x9E3779B97F4A7C15 0 0 w
  let w := writeStr 1 (if badB == 0 then "PASS " else "FAIL ") badB
  let w := writeStr 1 "compiler folded-base tail stores across non-tail calls (4096 slots) bad=" w
  let w := printU64 badB w
  let w := writeStr 1 "\n" w
  let total := badA + badB
  let w := writeStr 1 "props_compiler total_bad=" w
  let w := printU64 total w
  let w := writeStr 1 "\n" w
  after w (if total == 0 then 0 else 1)
