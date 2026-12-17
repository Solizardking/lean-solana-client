-- prog/entry/entry.lean -- Solana entries: deshred, parse, sigverify and
-- Proof-of-History verification (P4, first slice: the front end of replay).
-- Rules pinned to Agave v4.4.2 (fetched from raw.githubusercontent.com,
-- tag v4.4.2):
--   ledger/src/shredder.rs  deshred: data shreds with consecutive indices,
--                           payload[88..size] concatenated, ending at the
--                           first DATA_COMPLETE_SHRED; the bytes are
--                           wincode::serialize(&Vec<Entry>)
--   entry/src/entry.rs      Entry { num_hashes u64, hash [32],
--                           transactions Vec<VersionedTransaction> };
--                           next_hash_with_signatures; hash_signatures
--   entry/src/poh.rs        hash = sha256(hash) per hash; record mixes in
--                           sha256(hash ‖ mixin)
--   merkle-tree/src/merkle_tree.rs
--                           leaf sha256(0x00 ‖ sig), node
--                           sha256(0x01 ‖ l ‖ r), an odd level pairs its
--                           last node with itself; one leaf is the root
-- Transactions use Solana's wire format: short_vec signatures, then the
-- message (legacy, or 0x80 | version for v0 with address table lookups).
--
-- Entry table (et), 40 bytes per entry:
--   0 num_hashes  8 hash ptr  16 tx count  24 first tx  32 signature count
-- Tx table (tt), 64 bytes per tx:
--   0 sig ptr  8 sig count  16 msg ptr  24 msg len  32 keys ptr
--   40 num_required_signatures  48 key count
-- Stats (st), u64 cells: 0 entries  8 txs  16 signatures  24 hashes
-- Scratch (sc): 192 bytes of hash input; node buffer (nb): 32 bytes per
-- signature in the largest entry.

namespace SolEntry

/-- short_vec (compact-u16) at p: value + (bytes << 32); bytes = 0 when the
    encoding is invalid or not canonical (as Solana's short_vec rejects). -/
def cu16 (p w : UInt64) : UInt64 :=
  let b0 := load8 p w
  if b0 < 0x80 then after b0 (b0 + ((1 : UInt64) <<< 32))
  else
    let b1 := load8 (p + 1) b0
    if b1 < 0x80 then
      (if b1 == 0 then after b1 0 else after b1 ((b0 &&& (0x7F : UInt64)) + (b1 <<< 7) + ((2 : UInt64) <<< 32)))
    else
      let b2 := load8 (p + 2) b1
      if b2 == 0 || b2 > 3 then after b2 0
      else after b2 ((b0 &&& (0x7F : UInt64)) + ((b1 &&& (0x7F : UInt64)) <<< 7) + (b2 <<< 14) + ((3 : UInt64) <<< 32))

/-- Skip a short_vec of `unit`-byte items at p (bounded by e). 0 on error. -/
def skipVec (p e unit w : UInt64) : UInt64 :=
  let c := cu16 p w
  let len := c >>> 32
  let q := p + len + (c &&& 0xFFFFFFFF) * unit
  if len == 0 || q > e then after c 0 else after c q

/-- Skip n compiled instructions: program index u8, accounts short_vec<u8>,
    data short_vec<u8>. -/
partial def skipInstrs (p e n w : UInt64) : UInt64 :=
  if n == 0 then after w p
  else if p + 1 > e then after w 0
  else
    let q := skipVec (p + 1) e 1 w
    if q == 0 then after q 0
    else
      let r := skipVec q e 1 q
      if r == 0 then after r 0 else skipInstrs r e (n - 1) r

/-- Skip n v0 address table lookups: key [32], writable short_vec<u8>,
    readonly short_vec<u8>. -/
partial def skipLookups (p e n w : UInt64) : UInt64 :=
  if n == 0 then after w p
  else if p + 32 > e then after w 0
  else
    let q := skipVec (p + 32) e 1 w
    if q == 0 then after q 0
    else
      let r := skipVec q e 1 q
      if r == 0 then after r 0 else skipLookups r e (n - 1) r

/-- Parse the message at p into tx record rc. Returns its end, 0 on error. -/
def parseMsg (p e rc w : UInt64) : UInt64 :=
  if p + 1 > e then after w 0
  else
    let b0 := load8 p w
    -- 0x80 = v0; legacy messages start with num_required_signatures < 0x80
    if b0 > 0x80 then after b0 0
    else
      let h := if b0 == 0x80 then p + 1 else p
      if h + 3 > e then after b0 0
      else
        let nreq := load8 h b0
        let c := cu16 (h + 3) nreq
        let len := c >>> 32
        let nk := c &&& 0xFFFFFFFF
        let keys := h + 3 + len
        let bh := keys + 32 * nk
        if len == 0 || bh + 32 > e then after c 0
        else
          let w := store64 (rc + 32) keys c
          let w := store64 (rc + 40) nreq w
          let w := store64 (rc + 48) nk w
          let ci := cu16 (bh + 32) w
          let li := ci >>> 32
          if li == 0 then after ci 0
          else
            let q := skipInstrs (bh + 32 + li) e (ci &&& 0xFFFFFFFF) ci
            if q == 0 || b0 != 0x80 then after q q
            else
              let cl := cu16 q q
              let ll := cl >>> 32
              if ll == 0 then after cl 0
              else skipLookups (q + ll) e (cl &&& 0xFFFFFFFF) cl

/-- Parse one transaction at p into rc. Returns its end, 0 on error. -/
def parseTx (p e rc w : UInt64) : UInt64 :=
  let c := cu16 p w
  let len := c >>> 32
  let ns := c &&& 0xFFFFFFFF
  let msg := p + len + 64 * ns
  if len == 0 || msg > e then after c 0
  else
    let w := store64 rc (p + len) c
    let w := store64 (rc + 8) ns w
    let w := store64 (rc + 16) msg w
    let q := parseMsg msg e rc w
    if q == 0 then after q 0
    else
      let w := store64 (rc + 24) (q - msg) q
      after w q

/-- Parse n transactions; returns (end, 0 on error). Adds signature counts
    into the entry record's cell at er+32 and the stats. -/
partial def parseTxs (p e tt ti n er st w : UInt64) : UInt64 :=
  if n == 0 then after w p
  else
    let rc := tt + ti * 64
    let q := parseTx p e rc w
    if q == 0 then after q 0
    else
      let ns := load64 (rc + 8) q
      let a := load64 (er + 32) ns
      let w := store64 (er + 32) (a + ns) a
      let b := load64 (st + 16) w
      let w := store64 (st + 16) (b + ns) b
      parseTxs q e tt (ti + 1) (n - 1) er st w

/-- Parse n entries. Returns the end pointer, 0 on error. -/
partial def parseEntries (p e et tt ti i n st w : UInt64) : UInt64 :=
  if i == n then after w p
  else if p + 48 > e then after w 0
  else
    let er := et + i * 40
    let nh := load64 p w
    let ntx := load64 (p + 40) nh
    let w := store64 er nh ntx
    let w := store64 (er + 8) (p + 8) w
    let w := store64 (er + 16) ntx w
    let w := store64 (er + 24) ti w
    let w := store64 (er + 32) 0 w
    let a := load64 (st + 8) w
    let w := store64 (st + 8) (a + ntx) a
    let b := load64 (st + 24) w
    let w := store64 (st + 24) (b + nh) b
    let q := if ntx > 65535 then after w 0 else parseTxs (p + 48) e tt ti ntx er st w
    if q == 0 then after q 0
    else parseEntries q e et tt (ti + ntx) (i + 1) n st q

/-- Parse wincode Vec<Entry> in [p, e). Returns 1 iff it parses and ends
    exactly at e. Fills et, tt and st (st must start zeroed). -/
def parse (p e et tt st w : UInt64) : UInt64 :=
  if p + 8 > e then after w 0
  else
    let n := load64 p w
    let w := store64 st n n
    let q := if n > 1000000 then after w 0 else parseEntries (p + 8) e et tt 0 0 n st w
    if q == e then after q 1 else after q 0

/-- Leaf hashes sha256(0x00 ‖ sig) for k signatures starting at sig ptr s
    into nb + 32*j. -/
partial def leaves (s k j nb sc w : UInt64) : UInt64 :=
  if k == 0 then after w j
  else
    let w := store8 sc 0 w
    let w := CU.copy (sc + 1) s 64 w
    let w := Sha2.sha256Raw sc 65 (nb + 32 * j) w
    leaves (s + 64) (k - 1) (j + 1) nb sc w

/-- Leaves for the signatures of txs [ti, ti+n). Returns the leaf count. -/
partial def txLeaves (tt ti n j nb sc w : UInt64) : UInt64 :=
  if n == 0 then after w j
  else
    let rc := tt + ti * 64
    let s := load64 rc w
    let k := load64 (rc + 8) s
    let j := leaves s k j nb sc k
    txLeaves tt (ti + 1) (n - 1) j nb sc j

/-- One Merkle level of length len in place: node i = sha256(0x01 ‖ l ‖ r). -/
partial def level (nb len i sc w : UInt64) : UInt64 :=
  if 2 * i >= len then w
  else
    let l := nb + 64 * i
    let r := if 2 * i + 1 < len then l + 32 else l
    let w := store8 sc 1 w
    let w := CU.copy (sc + 1) l 32 w
    let w := CU.copy (sc + 33) r 32 w
    let w := Sha2.sha256Raw sc 65 (nb + 32 * i) w
    level nb len (i + 1) sc w

partial def levels (nb len sc w : UInt64) : UInt64 :=
  if len <= 1 then w
  else
    let w := level nb len 0 sc w
    levels nb ((len + 1) / 2) sc w

/-- hash_signatures over the entry's transactions -> 32 bytes at nb.
    No signatures gives Hash::default (zeros). -/
def mixin (tt ti n nb sc w : UInt64) : UInt64 :=
  let k := txLeaves tt ti n 0 nb sc w
  if k == 0 then CU.zero nb 32 k
  else levels nb k sc k

partial def hashN (cur n w : UInt64) : UInt64 :=
  if n == 0 then w else hashN cur (n - 1) (Sha2.sha256Raw cur 32 cur w)

/-- next_hash_with_signatures, in place on the 32 bytes at cur. -/
def nextHash (cur nh ntx tt ti nb sc w : UInt64) : UInt64 :=
  if nh == 0 && ntx == 0 then w
  else
    let w := hashN cur (if nh == 0 then 0 else nh - 1) w
    if ntx == 0 then Sha2.sha256Raw cur 32 cur w
    else
      let w := mixin tt ti ntx nb sc w
      let w := CU.copy sc cur 32 w
      let w := CU.copy (sc + 32) nb 32 w
      Sha2.sha256Raw sc 64 cur w

/-- Verify the PoH chain of entries [i, n) from the hash at cur. Returns n
    when every entry's hash matches (cur ends at the last hash), else the
    index of the first entry that does not. -/
partial def verifyPoh (et tt i n cur nb sc w : UInt64) : UInt64 :=
  if i == n then after w n
  else
    let er := et + i * 40
    let nh := load64 er w
    let hp := load64 (er + 8) nh
    let ntx := load64 (er + 16) hp
    let ti := load64 (er + 24) ntx
    let w := nextHash cur nh ntx tt ti nb sc ti
    let eq := CU.ctEq cur hp 32 w
    if eq == 1 then verifyPoh et tt (i + 1) n cur nb sc eq else after eq i

/-- Strict ed25519 over every signature of txs [i, n): signature j checks
    against account key j over the message bytes, and the signature count
    equals num_required_signatures. Returns the number of txs that fail. -/
partial def sigs (rc k j vb w : UInt64) : UInt64 :=
  if j == k then after w 1
  else
    let s := load64 rc w
    let m := load64 (rc + 16) s
    let ml := load64 (rc + 24) m
    let keys := load64 (rc + 32) ml
    let mk := CU.arenaMark keys
    let ok := Ed.verifyStrict (keys + 32 * j) m ml (s + 64 * j) vb mk
    let w := CU.arenaReset mk ok
    if ok == 1 then sigs rc k (j + 1) vb w else after w 0

partial def sigverify (tt i n bad vb w : UInt64) : UInt64 :=
  if i == n then after w bad
  else
    let rc := tt + i * 64
    let k := load64 (rc + 8) w
    let nreq := load64 (rc + 40) k
    let nk := load64 (rc + 48) nreq
    let ok := if k == nreq && k > 0 && k <= nk then sigs rc k 0 vb nk else after nk 0
    sigverify tt (i + 1) n (if ok == 1 then bad else bad + 1) vb ok

/-- Shredder::deshred over n data shards. dq/dw: u64 arrays of each shard's
    pointer and width, where a shard is a data shred's payload[64 ..
    64+width) (width = proofOffset - 96, Agave's erasure shard), so original
    and Reed-Solomon recovered shreds deshred alike. Rules as Agave:
    data variant; indices consecutive from the first; no shred after one
    with DATA_COMPLETE (0x40); 88 <= size <= 64+width (ShredData::get_data);
    the last one is DATA_COMPLETE. Appends payload[88..size) to out and
    returns the length, or 0xFFFFFFFFFFFFFFFF on error. -/
partial def deshredLoop (dq dw n i first out len w : UInt64) : UInt64 :=
  if i == n then after w len
  else
    let q := load64 (dq + 8 * i) w
    let wd := load64 (dw + 8 * i) q
    let v := load8 q wd
    let ix := load32 (q + 9) v
    let fl := load8 (q + 21) ix
    let sz := load16 (q + 22) fl
    let hi := v &&& 0xF0
    let okv := (hi == 0x90 || hi == 0xB0) && ix == (if i == 0 then ix else first + i)
               && sz >= 88 && sz <= 64 + wd
    let last := i + 1 == n
    let dc := fl &&& 0x40 != 0
    if !okv || (dc && !last) || (last && !dc) then after sz 0xFFFFFFFFFFFFFFFF
    else
      let w := CU.copy (out + len) (q + 24) (sz - 88) sz
      deshredLoop dq dw n (i + 1) (if i == 0 then ix else first) out (len + sz - 88) w

def deshred (dq dw n out w : UInt64) : UInt64 :=
  if n == 0 then after w 0xFFFFFFFFFFFFFFFF else deshredLoop dq dw n 0 0 out 0 w

end SolEntry
