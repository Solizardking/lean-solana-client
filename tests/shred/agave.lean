-- tests/shred/agave.lean -- second, independent source for prog/shred/shred.lean:
-- 64 real Merkle shreds (one 32:32 FEC set) made by Agave v4.4.2's own
-- Shredder (scripts/shred_fixtures; bytes and provenance in
-- tests/shred/fixtures/). scripts/shred_agave_bin.py pipes them in as
--   [leader pk 32][Agave's Merkle root 32][count u64]
--   then per shred [kind u64: 1 data, 2 code][index u64][len u64][payload]
-- Kind, index and root are Agave's own reports (MANIFEST.txt). The other
-- expectations are the generator's fixed inputs (slot 1000, parent 999,
-- version 50093, last batch in the slot, 3000 bytes of (i * 7) % 251) and
-- 4.4.2 rules (a 32:32 batch has proof size 6; the last batch in a slot is
-- resigned; only its last data shred carries LAST_SHRED_IN_SLOT).
--   agave-parse   all 64 parse as Agave labels them: slot, version, fec set
--                 0, proof size 6, resigned; 32 data (parent offset 1) and
--                 32 code (32:32, position = index); shard indices 0..63
--                 each appear once
--   agave-root    each shred's own proof walk yields Agave's Merkle root
--   agave-sig     each shred verifies under the leader key; a key one bit
--                 off is rejected
--   agave-data    the data bodies, in index order, are exactly the 3000
--                 input bytes; flags are 0 except LAST_SHRED_IN_SLOT on 31
--   agave-tamper  a flipped body, parity or chained-root byte fails; a
--                 flipped retransmitter-signature byte does not (that field
--                 lies outside the Merkle leaf, as in Agave; checking the
--                 retransmitter's signature is not implemented yet)
-- Prints one PASS/FAIL line per test; tests/run_shred.sh greps them.

open PP

-- state cells at st (u64 each), written by `scan`:
--   0 parse ok   8 root ok   16 sig ok   24 data seen   32 code seen
--   40 shard bitmap   48 body ok   56 body bytes   64 flags ok
--   72 first data record   80 first code record (both start at a zeroed
--   dummy record, so a missing kind fails the tests instead of faulting)

/-- 1 iff the n bytes at b are ((g + j) * 7) % 251 for j < n. -/
partial def bodyOk (b g n w : UInt64) : UInt64 :=
  if n == 0 then after w 1
  else
    let x := load8 b w
    if x == (g * 7) % 251 then bodyOk (b + 1) (g + 1) (n - 1) x else after x 0

/-- AND ok (0/1) into the flag cell at c. -/
def andCell (c ok w : UInt64) : UInt64 :=
  let a := load64 c w
  store64 c (if ok == 1 then a else 0) a

/-- One pass over the records in [p, endp). -/
partial def scan (p endp pk root inf sc vb st w : UInt64) : UInt64 :=
  if p >= endp then w
  else
    let kind := load64 p w
    let index := load64 (p + 8) kind
    let len := load64 (p + 16) index
    let s := p + 24
    let ok := Shred.parse s len inf len
    let k := load64 inf ok
    let sl := load64 (inf + 8) k
    let ix := load64 (inf + 16) sl
    let ve := load64 (inf + 24) ix
    let fe := load64 (inf + 32) ve
    let ps := load64 (inf + 40) fe
    let rs := load64 (inf + 48) ps
    let sd := load64 (inf + 56) rs
    let pa := load64 (inf + 64) sd
    let fl := load64 (inf + 72) pa
    let sz := load64 (inf + 80) fl
    let nd := load64 (inf + 88) sz
    let nc := load64 (inf + 96) nd
    let pos := load64 (inf + 104) nc
    let common := ok == 1 && k == kind && ix == index && sl == 1000
      && ve == 50093 && fe == 0 && ps == 6 && rs == 1 && sd < 64
    let shape := (k == 1 && pa == 1) || (k == 2 && nd == 32 && nc == 32 && pos == index)
    let isData := ok == 1 && k == 1
    -- data bodies arrive in index order and continue the input pattern
    let nData := load64 (st + 24) pos
    let seen := load64 (st + 56) nData
    let bOk := if kind == 1 then
        (if isData && ix == nData then bodyOk (s + 88) seen (sz - 88) seen
         else after seen 0)
      else after seen 1
    -- (each branch result is consumed by the very next effect, as lsc's
    -- effect checker requires)
    let w := andCell (st + 48) bOk bOk
    let fOk := k != 1 || (ix == 31 && fl == 0xC0) || (ix != 31 && fl == 0)
    -- Merkle root from the shred's own proof, then the leader signature
    let r := if ok == 1 then Shred.merkleRoot s inf sc w else after w 0
    let eq := if r == 1 then vCmp (sc + 1280) root 32 r else after r 0
    let v := Shred.verify s len pk inf sc vb eq
    let w := andCell st (if common && shape then 1 else 0) v
    let w := andCell (st + 8) eq w
    let w := andCell (st + 16) v w
    let w := andCell (st + 64) (if fOk then 1 else 0) w
    let w := store64 (st + 24) (if isData then nData + 1 else nData) w
    let w := store64 (st + 56) (if isData then seen + sz - 88 else seen) w
    let nCode := load64 (st + 32) w
    let w := store64 (st + 32) (if ok == 1 && k == 2 then nCode + 1 else nCode) nCode
    let bm := load64 (st + 40) w
    let w := store64 (st + 40) (if common then bm ||| (1 <<< sd) else bm) bm
    let fd := load64 (st + 72) w
    let w := store64 (st + 72) (if isData && nData == 0 then p else fd) fd
    let fc := load64 (st + 80) w
    let w := store64 (st + 80) (if ok == 1 && k == 2 && nCode == 0 then p else fc) fc
    scan (s + len) endp pk root inf sc vb st w

def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 2097152 w
  let n := CU.readAll inp 0 inp
  let aux := CU.mmap 16384 n
  let inf := aux
  let st := aux + 256
  let pkBad := aux + 384
  let sc := aux + 2048                          -- 2048 bytes
  let vb := aux + 4096                          -- 4096 bytes
  let cp := aux + 8192                          -- 1280-byte copy area
  let dummy := aux + 12288                      -- zeroed record (len 0)
  let pk := inp
  let root := inp + 32
  let count := load64 (inp + 64) aux
  let w := store64 st 1 count
  let w := store64 (st + 8) 1 w
  let w := store64 (st + 16) 1 w
  let w := store64 (st + 48) 1 w
  let w := store64 (st + 64) 1 w
  let w := store64 (st + 72) dummy w
  let w := store64 (st + 80) dummy w
  let w := scan (inp + 72) (inp + n) pk root inf sc vb st w
  let pOk := load64 st w
  let nData := load64 (st + 24) pOk
  let nCode := load64 (st + 32) nData
  let bm := load64 (st + 40) nCode
  let full := count == 64 && nData == 32 && nCode == 32

  -- T1: agave-parse
  let w := report "agave-parse"
    (if pOk == 1 && full && bm == 0xFFFFFFFFFFFFFFFF then 1 else 0) bm

  -- T2: agave-root
  let rOk := load64 (st + 8) w
  let w := report "agave-root" (if rOk == 1 && full then 1 else 0) rOk

  -- T3: agave-sig (then the first data shred under a one-bit-off key)
  let fd := load64 (st + 72) w
  let fc := load64 (st + 80) fd
  let dLen := load64 (fd + 16) fc
  let cLen := load64 (fc + 16) dLen
  let sOk := load64 (st + 16) cLen
  let w := CU.copy pkBad pk 32 sOk
  let w := CU.flipBit pkBad 1 w
  let bad := Shred.verify (fd + 24) dLen pkBad inf sc vb w
  let w := report "agave-sig" (if sOk == 1 && full && bad == 0 then 1 else 0) bad

  -- T4: agave-data
  let bOk := load64 (st + 48) w
  let seen := load64 (st + 56) bOk
  let fOk := load64 (st + 64) seen
  let w := report "agave-data"
    (if bOk == 1 && fOk == 1 && seen == 3000 && full then 1 else 0) fOk

  -- T5: agave-tamper, on copies. Resigned, proof size 6, so a data shred is
  -- body 88..987, chained root 987..1019, proof 1019..1139, retransmitter
  -- signature 1139..1203; a code shred is parity 89..1012, chained root
  -- 1012..1044, proof 1044..1164, retransmitter signature 1164..1228.
  let w := CU.copy cp (fd + 24) dLen w
  let w := CU.flipBit (cp + 188) 1 w             -- data body byte
  let t1 := Shred.verify cp dLen pk inf sc vb w
  let w := CU.copy cp (fd + 24) dLen t1
  let w := CU.flipBit (cp + 1000) 1 w            -- chained Merkle root byte
  let t2 := Shred.verify cp dLen pk inf sc vb w
  let w := CU.copy cp (fd + 24) dLen t2
  let w := CU.flipBit (cp + 1150) 1 w            -- retransmitter signature byte
  let t3 := Shred.verify cp dLen pk inf sc vb w
  let w := CU.copy cp (fc + 24) cLen t3
  let w := CU.flipBit (cp + 189) 1 w             -- parity byte
  let t4 := Shred.verify cp cLen pk inf sc vb w
  let w := CU.copy cp (fc + 24) cLen t4
  let t5 := Shred.verify cp cLen pk inf sc vb w  -- untouched copy still ok
  let w := report "agave-tamper"
    (if t1 == 0 && t2 == 0 && t3 == 1 && t4 == 0 && t5 == 1 then 1 else 0) t5
  after w 0
