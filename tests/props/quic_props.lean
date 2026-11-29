/-! Property/regression tests for the QUIC parser-hardening bugs fixed in
    7623448 (STREAM/CRYPTO length past packet end, onCrypto/onStream
    off+n wrap, ACK spans clamped to sent packet numbers, ACK range-count
    cap) and fc3f20a (PTO rearm on ACK).

    Pure computation only: all state lives in one mmap'd QC region, exactly
    as in tests/quic/fuzz_frames.lean; no sockets are touched.

    Prints one PASS/FAIL line per property; the runner requires bad=0. -/

open LSC PP QC in
/-- 1 iff all n bytes at p equal b -/
partial def allEq (p n b w : UInt64) : UInt64 :=
  if n == 0 then after w 1 else
    let x := load8 p w
    if x != b then after x 0 else allEq (p + 1) (n - 1) b x

open LSC PP QC in
def report (name : String) (bad w : UInt64) : UInt64 :=
  let w := writeStr 1 (if bad == 0 then "PASS " else "FAIL ") w
  let w := writeStr 1 name w
  let w := writeStr 1 " bad=" w
  let w := printU64 bad w
  writeStr 1 "\n" w

/- ── A. onCrypto / onStream rejection sweep ─────────────────────────────
   Rejected (off, n) pairs must write nothing and leave F_CONTIG /
   F_SRXCONTIG untouched. Includes wrap pairs (off near 2^64) that the
   pre-fix `off + n > limit` check let through when the sum wrapped. -/

open LSC PP QC in
def crOff (k : UInt64) : UInt64 :=
  if k == 0 then 0x10001 else if k == 1 then 0 else if k == 2 then 0x8000 else
  if k == 3 then 0xFFFFFFFFFFFFFFF6 else if k == 4 then 20 else
  if k == 5 then 0x10000 else if k == 6 then 0xFFFF else 0x8000000000000000

open LSC PP QC in
def crN (k : UInt64) : UInt64 :=
  if k == 0 then 16 else if k == 1 then 0x10001 else if k == 2 then 0x8001 else
  if k == 3 then 20 else if k == 4 then 0xFFFFFFFFFFFFFFF6 else
  if k == 5 then 1 else if k == 6 then 2 else 0x8000000000000000

open LSC PP QC in
partial def sweepCrypto (c data k bad w : UInt64) : UInt64 :=
  if k >= 8 then after w bad else
    -- reset sentinels: CRX(0) and HAVE(0) filled with 0x5A, contig = 7
    let w := CU.fill (c + CRX 0) 0x5A 0x10000 w
    let w := CU.fill (c + HAVE 0) 0x5A 0x10000 w
    let w := st c (F_CONTIG + 0) 7 w
    let w := onCrypto c 0 (crOff k) data (crN k) w
    let e1 := allEq (c + CRX 0) 0x10000 0x5A w
    let e2 := allEq (c + HAVE 0) 0x10000 0x5A e1
    let g := ld c (F_CONTIG + 0) e2
    let ok := if e1 == 1 && e2 == 1 && g == 7 then 0 else 1
    sweepCrypto c data (k + 1) (bad + ok) g

open LSC PP QC in
def stOff (k : UInt64) : UInt64 :=
  if k == 0 then 0x100001 else if k == 1 then 0 else if k == 2 then 0x80000 else
  if k == 3 then 0xFFFFFFFFFFFFFFF6 else if k == 4 then 20 else
  if k == 5 then 0x100000 else if k == 6 then 0xFFFF0 else 0x8000000000000000

open LSC PP QC in
def stN (k : UInt64) : UInt64 :=
  if k == 0 then 16 else if k == 1 then 0x100001 else if k == 2 then 0x80010 else
  if k == 3 then 20 else if k == 4 then 0xFFFFFFFFFFFFFFF6 else
  if k == 5 then 1 else if k == 6 then 32 else 16

open LSC PP QC in
partial def sweepStream (c data k bad w : UInt64) : UInt64 :=
  if k >= 8 then after w bad else
    let w := CU.fill (c + SRX) 0xA5 0x100000 w
    let w := CU.fill (c + SRXH) 0xA5 0x100000 w
    let w := st c F_SRXCONTIG 9 w
    let w := st c F_SRXFIN 0 w
    let w := onStream c (stOff k) data (stN k) 1 w
    let e1 := allEq (c + SRX) 0x100000 0xA5 w
    let e2 := allEq (c + SRXH) 0x100000 0xA5 e1
    let g := ld c F_SRXCONTIG e2
    let f := ld c F_SRXFIN g
    let ok := if e1 == 1 && e2 == 1 && g == 9 && f == 0 then 0 else 1
    sweepStream c data (k + 1) (bad + ok) f

/- ── B. frames-level: declared length past packet end ─────────────────
   A CRYPTO (type 6) or STREAM (type 0x0F) frame whose length field runs
   past endp must stop parsing (return 3) and write nothing. A well-formed
   short frame must still be accepted (return 1, bytes land). -/

open LSC PP QC in
def framesTest (c buf w : UInt64) : UInt64 :=
  let data := buf + 64
  let w := CU.fill data 0x41 16 w
  -- CRYPTO frame: [06][off=0][len varint 100 = 40 64][10 bytes], endp at +13
  let w := store8 buf 6 w
  let w := store8 (buf + 1) 0 w
  let w := store8 (buf + 2) 0x40 w
  let w := store8 (buf + 3) 0x64 w
  let w := CU.copy (buf + 4) data 10 w
  let w := CU.fill (c + CRX 0) 0x5A 0x10000 w
  let r := frames c 0 buf (buf + 14) 0 w
  let e1 := allEq (c + CRX 0) 0x10000 0x5A r
  let bad1 := if r == 3 && e1 == 1 then 0 else 1
  -- STREAM frame: [0F][id=0][off=0][len varint 100][10 bytes]
  let w := store8 buf 0x0F e1
  let w := store8 (buf + 1) 0 w
  let w := store8 (buf + 2) 0 w
  let w := store8 (buf + 3) 0x40 w
  let w := store8 (buf + 4) 0x64 w
  let w := CU.copy (buf + 5) data 10 w
  let w := CU.fill (c + SRX) 0xA5 0x100000 w
  let r := frames c 0 buf (buf + 15) 0 w
  let e2 := allEq (c + SRX) 0x100000 0xA5 r
  let bad2 := if r == 3 && e2 == 1 then 0 else 1
  -- well-formed STREAM frame, len=10: [0E][id=0][off=0][len=10][10 bytes]
  let w := store8 buf 0x0E e2
  let w := store8 (buf + 1) 0 w
  let w := store8 (buf + 2) 0 w
  let w := store8 (buf + 3) 10 w
  let w := CU.copy (buf + 4) data 10 w
  let r := frames c 0 buf (buf + 14) 0 w
  let x := load8 (c + SRX) r
  let bad3 := if r == 1 && x == 0x41 then 0 else 1
  bad1 + bad2 + bad3

/- ── C. ackSpan clamped to packet numbers actually sent ──────────────
   np (next 1-RTT pn) = 10. A hostile ACK span [0, 1000000] must ack only
   pn 0..9: the (planted, never-sent) entry for pn 500 must stay state=1
   and ACKED_BYTES / INFLIGHT must reflect exactly 10 packets of 100 B. -/

open LSC PP QC in
partial def plantSent (c pn w : UInt64) : UInt64 :=
  if pn >= 10 then after w w else
    let e := ent c pn
    let w := store64 e 0 w
    let w := store64 (e + 8) 100 w
    let w := store64 (e + 16) ((1 : UInt64) <<< 56 ||| 100) w
    let w := store64 (e + 24) 0 w
    plantSent c (pn + 1) w

open LSC PP QC in
partial def countAcked (c pn bad w : UInt64) : UInt64 :=
  if pn >= 10 then after w bad else
    let s := load64 (ent c pn + 16) w
    countAcked c (pn + 1) (bad + (if s >>> 56 == 2 then 0 else 1)) s

open LSC PP QC in
def ackSpanTest (c w : UInt64) : UInt64 :=
  let w := st c (F_PN + 16) 10 w
  let w := st c F_INFLIGHT 1000 w
  let w := st c F_CWND 12000 w
  let w := st c F_SSTHRESH 0xFFFFFFFF w
  let w := st c F_RECOV 10 w
  let w := st c F_ACKED_BYTES 0 w
  let w := plantSent c 0 w
  -- planted never-sent entry at pn 500
  let e := ent c 500
  let w := store64 e 0 w
  let w := store64 (e + 8) 100 w
  let w := store64 (e + 16) ((1 : UInt64) <<< 56 ||| 100) w
  let w := store64 (e + 24) 0 w
  let w := ackSpan c 0 1000000 w
  let bad := countAcked c 0 0 w
  let s500 := load64 (ent c 500 + 16) bad
  let bad := bad + (if s500 >>> 56 == 1 then 0 else 1)
  let ab := ld c F_ACKED_BYTES s500
  let bad := bad + (if ab == 1000 then 0 else 1)
  let inf := ld c F_INFLIGHT ab
  bad + (if inf == 0 then 0 else 1)

/- ── D. ACK range-count cap (256) in onAck ────────────────────────────
   ACK frame (space 0): largest=9, delay=0, cnt=5000, firstRange=0, then
   zero bytes (each extra range = gap 0 + len 0 = 2 bytes). The returned
   cursor must advance past exactly 256 ranges, not 5000. -/

open LSC PP QC in
def ackCapTest (c buf w : UInt64) : UInt64 :=
  let w := CU.zero buf 30000 w
  let w := store8 buf 9 w
  let w := store8 (buf + 1) 0 w
  let w := store8 (buf + 2) 0x53 w        -- varint(5000) = 0x5388
  let w := store8 (buf + 3) 0x88 w
  let w := store8 (buf + 4) 0 w
  let r := onAck c 0 buf 2 w
  let bad1 := if r == buf + 5 + 512 then 0 else 1
  -- sanity: cnt=2 advances past exactly 2 ranges
  let w := store8 (buf + 2) 2 r
  let w := store8 (buf + 3) 0 w
  let r := onAck c 0 buf 2 w
  bad1 + (if r == buf + 4 + 4 then 0 else 1)

/- ── E. PTO rearm on ACK (fc3f20a) ────────────────────────────────────
   A newly-largest ACK in the 1-RTT space must move F_PTO off its stale
   sentinel to tn + 2*srtt + 20 ms and advance F_LACKED. Pre-fix, F_PTO
   was left at the old deadline. -/

open LSC PP QC in
def ptoTest (c buf w : UInt64) : UInt64 :=
  let w := st c (F_PN + 16) 10 w
  let w := st c F_LACKED 0 w
  let w := st c F_PTO 111 w
  let w := st c F_SRTT 0 w
  let w := st c F_FLOOR 0 w
  let w := st c F_PTON 3 w
  let tn0 := now c w
  let e := ent c 5
  let w := store64 (e + 24) tn0 tn0
  -- ACK frame: largest=5, delay=0, cnt=0, firstRange=5
  let w := store8 buf 5 w
  let w := store8 (buf + 1) 0 w
  let w := store8 (buf + 2) 0 w
  let w := store8 (buf + 3) 5 w
  let w := onAck c 2 buf 2 w
  let pto := ld c F_PTO w
  let bad1 := if pto != 111 && pto > tn0 then 0 else 1
  let la := ld c F_LACKED pto
  let bad2 := if la == 6 then 0 else 1
  let srtt := ld c F_SRTT la
  let bad3 := bad1 + bad2 + (if srtt != 0 || pto > tn0 then 0 else 1)
  -- hostile ACK for a pn never sent (largest=50 >= np=10, same 7623448
  -- hardening): no RTT sample, no PTO rearm, F_LACKED unchanged
  let w := st c F_PTO 222 srtt
  let w := st c F_LACKED 0 w
  let w := store8 buf 50 w
  let w := store8 (buf + 1) 0 w
  let w := store8 (buf + 2) 0 w
  let w := store8 (buf + 3) 50 w
  let w := onAck c 2 buf 2 w
  let pto2 := ld c F_PTO w
  let la2 := ld c F_LACKED pto2
  bad3 + (if pto2 == 222 && la2 == 0 then 0 else 1)

open LSC PP QC in
def lsc_main (w : UInt64) : UInt64 :=
  let c := CU.mmap REGION w
  let data := CU.mmap 4096 c
  let w := CU.fill data 0x41 4096 data
  let b1 := sweepCrypto c data 0 0 w
  let w := report "quic onCrypto reject sweep (8 wrap/oversize pairs, no writes)" b1 b1
  let b2 := sweepStream c data 0 0 w
  let w := report "quic onStream reject sweep (8 wrap/oversize pairs, no writes)" b2 b2
  let buf := c + RXD + 4096
  let b3 := framesTest c buf w
  let w := report "quic frames STREAM/CRYPTO length past packet end rejected, valid frame accepted" b3 b3
  let b4 := ackSpanTest c w
  let w := report "quic ackSpan clamped to sent packet numbers" b4 b4
  let b5 := ackCapTest c buf w
  let w := report "quic ACK range count capped at 256" b5 b5
  let b6 := ptoTest c buf w
  let w := report "quic PTO rearmed on ACK (fc3f20a)" b6 b6
  let total := b1 + b2 + b3 + b4 + b5 + b6
  let w := writeStr 1 "props_quic total_bad=" w
  let w := printU64 total w
  let w := writeStr 1 "\n" w
  after w (if total == 0 then 0 else 1)
