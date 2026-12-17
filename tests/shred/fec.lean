-- tests/shred/fec.lean -- Lean Reed–Solomon recovery (prog/shred/fec.lean)
-- against the same pinned Agave v4.4.2 fixture as tests/shred/agave.lean:
-- scripts/shred_agave_bin.py pipes the 64 shreds in as
--   [leader pk 32][Agave's Merkle root 32][count u64]
--   then per shred [kind u64][index u64][len u64][payload]
-- Each shred is parsed with Shred.parse; its erasure shard (data:
-- payload[64..987], code: payload[89..1012], 923 bytes each) is staged
-- under the parser's own erasure index. Scenarios then hand ShredFec a
-- subset by index bitmap and compare the recovered 32 data shards
-- byte-for-byte against the staged originals:
--   fec-init       the ctx tables and generator rows build
--   fec-identity   all 32 data shards present: recovery is the identity
--   fec-few-drops  data 3 and 17 dropped, coding 3 and 17 in their place
--   fec-max-drops  all 32 data shards dropped: coding shards alone recover
--   fec-too-few    31 shards only: recovery refuses (returns 0)
--   fec-duplicate  a duplicated index: recovery refuses (returns 0)
-- Prints one PASS/FAIL line per test; tests/run_shred.sh greps them.

open PP

/-- Stage every record's erasure shard under its parsed erasure index. -/
partial def stage (p endp inf stIdx stShards slot w : UInt64) : UInt64 :=
  if p >= endp then w
  else
    let len := load64 (p + 16) w
    let s := p + 24
    let ok := Shred.parse s len inf len
    let k := load64 inf ok
    let sd := load64 (inf + 56) k
    let w := store64 (stIdx + slot * 8) sd sd
    let w := CU.copy (stShards + slot * 923) (if k == 1 then s + 64 else s + 89) 923 w
    stage (s + len) endp inf stIdx stShards (slot + 1) w

/-- Copy the staged shards whose erasure index is set in bm into a
    scenario array, in staging order. Returns how many were copied. -/
partial def filt (stIdx stShards dIdx dShards bm i cnt w : UInt64) : UInt64 :=
  if i >= 64 then after w cnt
  else
    let x := load64 (stIdx + i * 8) w
    if bm &&& (1 <<< x) == 0 then filt stIdx stShards dIdx dShards bm (i + 1) cnt x
    else
      let w := store64 (dIdx + cnt * 8) x x
      let w := CU.copy (dShards + cnt * 923) (stShards + i * 923) 923 w
      filt stIdx stShards dIdx dShards bm (i + 1) (cnt + 1) w

def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 2097152 w
  let n := CU.readAll inp 0 inp
  let aux := CU.mmap 1048576 n
  let inf := aux
  let ctx := aux + 1024                    -- 8192 bytes, ShredFec workspace
  let stIdx := aux + 10240                 -- 64 u64 staged indices
  let stShards := aux + 10752              -- 64 * 923 staged shards
  let scIdx := aux + 73728                 -- scenario indices
  let scShards := aux + 74240              -- scenario shards
  let expIdx := aux + 139264               -- expected (data) indices
  let expShards := aux + 139776            -- 32 * 923 expected data shards
  let out := aux + 176128                  -- 32 * 923 recovered shards
  let count := load64 (inp + 64) aux
  let w := stage (inp + 72) (inp + n) inf stIdx stShards 0 count

  -- T0: fec-init
  let ok := ShredFec.init ctx w
  let w := report "fec-init" ok ok

  -- the expected data shards, staged in index order
  let ecnt := filt stIdx stShards expIdx expShards 0x00000000FFFFFFFF 0 0 w

  -- T1: fec-identity (indices 0..31)
  let cnt := filt stIdx stShards scIdx scShards 0x00000000FFFFFFFF 0 0 ecnt
  let r := ShredFec.recover ctx scIdx scShards cnt 923 out cnt
  let eq := if r == 1 then vCmp out expShards 29536 r else after r 0
  let w := report "fec-identity" (if r == 1 && eq == 1 then 1 else 0) eq

  -- T2: fec-few-drops (data 3, 17 out; coding 3, 17 in)
  let bm2 : UInt64 := 0x00020008FFFDFFF7  -- bits 0..31 except 3, 17, plus 35 and 49
  let cnt := filt stIdx stShards scIdx scShards bm2 0 0 w
  let r := ShredFec.recover ctx scIdx scShards cnt 923 out cnt
  let eq := if r == 1 then vCmp out expShards 29536 r else after r 0
  let w := report "fec-few-drops" (if r == 1 && eq == 1 then 1 else 0) eq

  -- T3: fec-max-drops (indices 32..63: coding shards alone)
  let cnt := filt stIdx stShards scIdx scShards 0xFFFFFFFF00000000 0 0 w
  let r := ShredFec.recover ctx scIdx scShards cnt 923 out cnt
  let eq := if r == 1 then vCmp out expShards 29536 r else after r 0
  let w := report "fec-max-drops" (if r == 1 && eq == 1 then 1 else 0) eq

  -- T4: fec-too-few (indices 32..62: 31 shards)
  let cnt := filt stIdx stShards scIdx scShards 0x7FFFFFFF00000000 0 0 w
  let r := ShredFec.recover ctx scIdx scShards cnt 923 out cnt
  let w := report "fec-too-few" (if r == 0 then 1 else 0) r

  -- T5: fec-duplicate (index of slot 5 overwritten with slot 4's)
  let cnt := filt stIdx stShards scIdx scShards 0x00000000FFFFFFFF 0 0 w
  let x := load64 (scIdx + 32) cnt
  let w := store64 (scIdx + 40) x x
  let r := ShredFec.recover ctx scIdx scShards cnt 923 out w
  let w := report "fec-duplicate" (if r == 0 then 1 else 0) r
  after w 0
