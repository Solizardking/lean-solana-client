-- tests/poh/poh.lean -- a slot made by Agave v4.4.2, replayed by the Lean
-- client up to Proof of History (prog/entry/entry.lean, prog/shred/*).
-- scripts/poh_bin.py pipes tests/poh/fixtures in (layout in its header):
-- 160 entries (64 ticks of 12,500 hashes, 96 transaction entries holding
-- 192 transfers: legacy one-signer, legacy two-signer and v0 with an
-- address lookup table, 256 signatures), wincode-serialized by Agave and
-- shredded by Agave's Shredder into 2 chained FEC sets (64 data + 64 code).
--   poh-shreds      all 128 shreds parse, prove into their set's Merkle
--                   root and carry the leader's signature over it
--   poh-chain       set 0 chains to the seed root; set 32 to set 0's root
--   poh-deshred     Shredder::deshred over the 64 data shreds gives
--                   Agave's own wincode bytes, byte for byte
--   poh-entries     Vec<Entry> parses to the end, with Agave's counts of
--                   entries, ticks, transactions, signatures and hashes
--   poh-sigverify   all 256 ed25519 signatures verify (strict)
--   poh-verify      the PoH chain from the start hash reaches Agave's
--                   last hash, every entry hash matching
--   poh-tamper-hash a flipped bit in entry 77's hash: PoH stops at 77
--   poh-tamper-sig  a flipped bit in a signature in entry 1: sigverify
--                   counts 1 bad tx and the mixin breaks PoH at entry 1
--   poh-tamper-count num_hashes of entry 3 plus one: PoH stops at 3
--   poh-truncated   the entry bytes without their last byte do not parse;
--                   deshred without the last shred is refused
--   poh-recover     every data shred of set 0 and half of set 32 dropped;
--                   Reed-Solomon recovery from the coding shreds, then the
--                   whole pipeline again: same bytes, same last hash
-- Prints one PASS/FAIL line per test; tests/run_poh.sh greps them.

open PP

/-- Pass 1 over the shred records: Shred.verify each (count in cnt), record
    each data shard's pointer/width by slot index and each set's Merkle
    root (roots + 32*(fec/32); every shred of a set must agree). -/
partial def pass1 (p endp leader inf sc vb dq dw roots cnt w : UInt64) : UInt64 :=
  if p >= endp then after w cnt
  else
    let kind := load64 p w
    let idx := load64 (p + 8) kind
    let fec := load64 (p + 16) idx
    let len := load64 (p + 24) fec
    let s := p + 32
    let nxt := s + ((len + 7) &&& 0xFFFFFFFFFFFFFFF8)
    let ok := Shred.verify s len leader inf sc vb len
    let po := load64 (inf + 112) ok
    let w := if kind == 1 && ok == 1 then
        let w := store64 (dq + 8 * idx) (s + 64) po
        store64 (dw + 8 * idx) (po - 96) w
      else po
    let r := roots + 32 * (fec / 32)
    let seen := load64 (roots + 64 + 8 * (fec / 32)) w   -- seen flags
    let same := if seen == 0 then
        let w := CU.copy r (sc + 1280) 32 seen
        let w := store64 (roots + 64 + 8 * (fec / 32)) 1 w
        after w 1
      else CU.ctEq r (sc + 1280) 32 seen
    pass1 nxt endp leader inf sc vb dq dw roots (if ok == 1 && same == 1 then cnt + 1 else cnt) same

/-- Pass 2: each shred's chained root (payload[po-32..po)) is the seed for
    set 0 and the previous set's root otherwise. Counts the shreds that chain. -/
partial def pass2 (p endp seed inf roots cnt w : UInt64) : UInt64 :=
  if p >= endp then after w cnt
  else
    let fec := load64 (p + 16) w
    let len := load64 (p + 24) fec
    let s := p + 32
    let nxt := s + ((len + 7) &&& 0xFFFFFFFFFFFFFFF8)
    let ok := Shred.parse s len inf len
    let po := load64 (inf + 112) ok
    let want := if fec == 0 then seed else roots + 32 * (fec / 32 - 1)
    let eq := CU.ctEq (s + po - 32) want 32 po
    pass2 nxt endp seed inf roots (if ok == 1 && eq == 1 then cnt + 1 else cnt) eq

/-- Stage for one FEC set: the shards of the kept shreds (bitmap over the
    erasure index), with their erasure indices, for ShredFec.recover. -/
partial def stageSet (p endp set keep inf idxs shards width cnt w : UInt64) : UInt64 :=
  if p >= endp then after w cnt
  else
    let kind := load64 p w
    let fec := load64 (p + 16) kind
    let len := load64 (p + 24) fec
    let s := p + 32
    let nxt := s + ((len + 7) &&& 0xFFFFFFFFFFFFFFF8)
    if fec != set then stageSet nxt endp set keep inf idxs shards width cnt len
    else
      let ok := Shred.parse s len inf len
      let e := load64 (inf + 56) ok
      if keep &&& (1 <<< e) == 0 then stageSet nxt endp set keep inf idxs shards width cnt e
      else
        let w := store64 (idxs + 8 * cnt) e e
        let w := CU.copy (shards + cnt * width) (if kind == 1 then s + 64 else s + 89) width w
        stageSet nxt endp set keep inf idxs shards width (cnt + 1) w

/-- Point dq/dw at 32 recovered shards (slots base..base+31). -/
partial def pointAt (dq dw base out width i w : UInt64) : UInt64 :=
  if i == 32 then w
  else
    let w := store64 (dq + 8 * (base + i)) (out + i * width) w
    let w := store64 (dw + 8 * (base + i)) width w
    pointAt dq dw base out width (i + 1) w

partial def countTicks (et i n c w : UInt64) : UInt64 :=
  if i == n then after w c
  else
    let k := load64 (et + i * 40 + 16) w
    countTicks et (i + 1) n (if k == 0 then c + 1 else c) k

/-- Parse + sigverify + PoH over the bytes at buf. Returns
    (parsed && no bad sig && PoH reaches last) as 1/0. -/
def replay (buf blen et tt st start last cur nb sc vb w : UInt64) : UInt64 :=
  let w := CU.zero st 32 w
  let ok := SolEntry.parse buf (buf + blen) et tt st w
  if ok == 0 then after ok 0
  else
    let n := load64 st ok
    let ntx := load64 (st + 8) n
    let bad := SolEntry.sigverify tt 0 ntx 0 vb ntx
    let w := CU.copy cur start 32 bad
    let r := SolEntry.verifyPoh et tt 0 n cur nb sc w
    let eq := CU.ctEq cur last 32 r
    if bad == 0 && r == n && eq == 1 then after eq 1 else after eq 0

def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 4194304 w
  let n := CU.readAll inp 0 inp
  let aux := CU.mmap 4194304 n
  let inf := aux
  let sc := aux + 256                       -- 1312 shred scratch; 192 entry scratch
  let vb := aux + 2048                      -- 4096 ed25519 scratch
  let roots := aux + 8192                   -- 2 roots + 2 seen flags
  let dq := aux + 8448                      -- 64 shard pointers
  let dw := aux + 8960                      -- 64 shard widths
  let cur := aux + 9472
  let st := aux + 9536
  let nb := aux + 9600                      -- 4096 Merkle nodes
  let ctx := aux + 16384                    -- 8192 ShredFec
  let et := aux + 32768                     -- 8192 entries * 40
  let tt := aux + 360448                    -- 4096 txs * 64
  let desh := aux + 655360                  -- deshredded bytes
  let fidx := aux + 917504                  -- recovery indices
  let fsh := aux + 918016                   -- 64 * width staged shards
  let fout := aux + 1048576                 -- 32 * width recovered
  let leader := inp
  let start := inp + 32
  let last := inp + 64
  let seed := inp + 96
  let xEnt := load64 (inp + 128) aux
  let xTx := load64 (inp + 136) xEnt
  let xSig := load64 (inp + 144) xTx
  let xHash := load64 (inp + 152) xSig
  let xTick := load64 (inp + 160) xHash
  let blen := load64 (inp + 168) xTick
  let agv := inp + 176
  let recs := agv + ((blen + 7) &&& 0xFFFFFFFFFFFFFFF8)
  let nrec := load64 recs blen
  let r0 := recs + 8
  let endp := inp + n

  -- poh-shreds
  let w := CU.zero roots 256 nrec
  let c := pass1 r0 endp leader inf sc vb dq dw roots 0 w
  let w := report "poh-shreds" (if c == nrec && nrec == 128 then 1 else 0) c

  -- poh-chain
  let c := pass2 r0 endp seed inf roots 0 w
  let w := report "poh-chain" (if c == nrec then 1 else 0) c

  -- poh-deshred
  let dl := SolEntry.deshred dq dw 64 desh w
  let eq := if dl == blen then CU.ctEq desh agv blen dl else after dl 0
  let w := report "poh-deshred" eq eq

  -- poh-entries
  let w := CU.zero st 32 w
  let ok := SolEntry.parse desh (desh + dl) et tt st w
  let ne := load64 st ok
  let nt := load64 (st + 8) ne
  let ns := load64 (st + 16) nt
  let nh := load64 (st + 24) ns
  let tk := countTicks et 0 ne 0 nh
  let w := report "poh-entries"
    (if ok == 1 && ne == xEnt && nt == xTx && ns == xSig && nh == xHash && tk == xTick then 1 else 0) tk

  -- poh-sigverify
  let bad := SolEntry.sigverify tt 0 nt 0 vb w
  let w := report "poh-sigverify" (if bad == 0 && nt > 0 then 1 else 0) bad

  -- poh-verify
  let w := CU.copy cur start 32 w
  let r := SolEntry.verifyPoh et tt 0 ne cur nb sc w
  let eq := CU.ctEq cur last 32 r
  let w := report "poh-verify" (if r == ne && eq == 1 then 1 else 0) eq

  -- poh-tamper-hash: entry 77's hash
  let hp := load64 (et + 77 * 40 + 8) w
  let w := CU.flipBit (hp + 5) 0x10 hp
  let w := CU.copy cur start 32 w
  let r := SolEntry.verifyPoh et tt 0 ne cur nb sc w
  let w := CU.flipBit (hp + 5) 0x10 r
  let w := report "poh-tamper-hash" (if r == 77 then 1 else 0) w

  -- poh-tamper-sig: first signature of entry 1's first tx
  let ti := load64 (et + 40 + 24) w
  let sp := load64 (tt + ti * 64) ti
  let w := CU.flipBit (sp + 9) 0x01 sp
  let bad := SolEntry.sigverify tt 0 nt 0 vb w
  let w := CU.copy cur start 32 bad
  let r := SolEntry.verifyPoh et tt 0 ne cur nb sc w
  let w := CU.flipBit (sp + 9) 0x01 r
  let w := report "poh-tamper-sig" (if bad == 1 && r == 1 then 1 else 0) w

  -- poh-tamper-count: entry 3's num_hashes + 1
  let k := load64 (et + 3 * 40) w
  let w := store64 (et + 3 * 40) (k + 1) k
  let w := CU.copy cur start 32 w
  let r := SolEntry.verifyPoh et tt 0 ne cur nb sc w
  let w := store64 (et + 3 * 40) k r
  let w := report "poh-tamper-count" (if r == 3 then 1 else 0) w

  -- poh-truncated
  let w := CU.zero st 32 w
  let t1 := SolEntry.parse desh (desh + dl - 1) et tt st w
  let t2 := SolEntry.deshred dq dw 63 desh t1
  let w := report "poh-truncated" (if t1 == 0 && t2 == 0xFFFFFFFFFFFFFFFF then 1 else 0) t2

  -- poh-recover: set 0 from coding alone; set 32 from odd data + odd coding
  let w := CU.zero desh dl w
  let w := CU.zero dq 512 w
  let ok0 := ShredFec.init ctx w
  let wd0 := load64 dw ok0        -- (zeroed: widths come from the parse)
  let c0 := stageSet r0 endp 0 0xFFFFFFFF00000000 inf fidx fsh 0 0 wd0
  let pw := load64 (inf + 112) c0
  let width0 := pw - 121                     -- a code shred was parsed last
  let c0 := stageSet r0 endp 0 0xFFFFFFFF00000000 inf fidx fsh width0 0 width0
  let g0 := ShredFec.recover ctx fidx fsh c0 width0 fout c0
  let w := pointAt dq dw 0 fout width0 0 g0
  let fout1 := fout + 32 * width0
  let c1 := stageSet r0 endp 32 0xAAAAAAAAAAAAAAAA inf fidx fsh 0 0 w
  let pw := load64 (inf + 112) c1
  let width1 := pw - 121
  let c1 := stageSet r0 endp 32 0xAAAAAAAAAAAAAAAA inf fidx fsh width1 0 width1
  let g1 := ShredFec.recover ctx fidx fsh c1 width1 fout1 c1
  let w := pointAt dq dw 32 fout1 width1 0 g1
  let dl2 := SolEntry.deshred dq dw 64 desh w
  let eq := if dl2 == blen then CU.ctEq desh agv blen dl2 else after dl2 0
  let ok := if eq == 1 then replay desh dl2 et tt st start last cur nb sc vb eq else after eq 0
  let w := report "poh-recover" (if ok0 == 1 && g0 == 1 && g1 == 1 && ok == 1 then 1 else 0) ok
  after w 0
