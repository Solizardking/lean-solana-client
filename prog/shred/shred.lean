-- prog/shred/shred.lean -- Merkle shred parser and verifier (P3 shreds, slice 1).
-- Layouts pinned to Agave v4.4.2 ledger/src/shred.rs, shred/merkle.rs,
-- shred/merkle_tree.rs, shred_data.rs and shred_code.rs (see
-- scripts/gen_shred_expected.py for the cited rules). Read-only: parses one
-- shred, recomputes its FEC set's Merkle root from the in-shred proof and
-- checks the leader's signature over that root. No erasure recovery yet.
--
-- Only the variants Agave 4.4.2 accepts are parsed: Merkle code 0x6?/0x7?
-- (resigned) and Merkle data 0x9?/0xB? (resigned); the low nibble is the
-- proof size. Legacy 0xA5 / 0x5A and anything else are rejected.
--
-- info cells (u64 each) written by `parse` at inf:
--   0 kind (1 data, 2 code)  8 slot  16 index  24 version  32 fecSetIndex
--   40 proofSize  48 resigned  56 erasureShardIndex  64 parentOffset
--   72 flags  80 size  88 numData  96 numCode  104 position  112 proofOffset
-- Scratch `sc` needs 1312 bytes: hash input at sc+0, current node at sc+1280.

namespace Shred

/-- variant byte -> 1 data, 2 code, 0 rejected. -/
def kindOf (v : UInt64) : UInt64 :=
  let hi := v &&& 0xF0
  if hi == 0x60 || hi == 0x70 then 2
  else if hi == 0x90 || hi == 0xB0 then 1
  else 0

def resignedOf (v : UInt64) : UInt64 :=
  let hi := v &&& 0xF0
  if hi == 0x70 || hi == 0xB0 then 1 else 0

/-- ShredData::SIZE_OF_PAYLOAD 1203, ShredCode::SIZE_OF_PAYLOAD 1228. -/
def payloadSize (k : UInt64) : UInt64 := if k == 1 then 1203 else 1228

/-- Parse the shred at p (len bytes received; anything past the payload size
    is ignored, as Agave truncates). Fills inf; returns 1 ok, 0 rejected. -/
def parse (p len inf w : UInt64) : UInt64 :=
  let v := load8 (p + 64) w
  let k := kindOf v
  let ps := v &&& 15
  let rs := resignedOf v
  let w := store64 inf k v
  if k == 0 then after w 0
  else if len < payloadSize k then after w 0
  else
    let slot := load64 (p + 65) w
    let idx := load32 (p + 73) slot
    let ver := load16 (p + 77) idx
    let fec := load32 (p + 79) ver
    let w := store64 (inf + 8) slot fec
    let w := store64 (inf + 16) idx w
    let w := store64 (inf + 24) ver w
    let w := store64 (inf + 32) fec w
    let w := store64 (inf + 40) ps w
    let w := store64 (inf + 48) rs w
    -- proof_offset = headers + capacity + 32 = payload - 20*ps - 64*resigned
    let po := payloadSize k - ps * 20 - rs * 64
    let w := store64 (inf + 112) po w
    if k == 1 then
      let par := load16 (p + 83) w
      let fl := load8 (p + 85) par
      let sz := load16 (p + 86) fl
      let w := store64 (inf + 64) par sz
      let w := store64 (inf + 72) fl w
      let w := store64 (inf + 80) sz w
      -- LAST_SHRED_IN_SLOT (0xC0) must include DATA_COMPLETE_SHRED (0x40);
      -- size must lie within headers (88) ..= headers + capacity (po - 32)
      if (fl &&& 0x80) != 0 && (fl &&& 0x40) == 0 then after w 0
      else if sz < 88 || sz > po - 32 then after w 0
      else if idx < fec then after w 0
      else
        let w := store64 (inf + 56) (idx - fec) w
        after w 1
    else
      let nd := load16 (p + 83) w
      let nc := load16 (p + 85) nd
      let pos := load16 (p + 87) nc
      let w := store64 (inf + 88) nd pos
      let w := store64 (inf + 96) nc w
      let w := store64 (inf + 104) pos w
      if nd == 0 || nc == 0 || pos >= nc then after w 0
      else
        let w := store64 (inf + 56) (nd + pos) w
        after w 1

/-- "\x00SOLANA_MERKLE_SHREDS_LEAF" (node = 0) or
    "\x01SOLANA_MERKLE_SHREDS_NODE" (node = 1), 26 bytes at dst. -/
def putPrefix (dst node w : UInt64) : UInt64 :=
  let w := store64 dst (if node == 1 then 0x5f414e414c4f5301 else 0x5f414e414c4f5300) w
  let w := store64 (dst + 8) 0x535f454c4b52454d w
  let w := store64 (dst + 16) (if node == 1 then 0x4f4e5f5344455248 else 0x454c5f5344455248) w
  let w := store8 (dst + 24) (if node == 1 then 68 else 65) w
  store8 (dst + 25) (if node == 1 then 69 else 70) w

/-- Fold the proof entries into the node at sc+1280 (join_nodes on the first
    20 bytes of each side). Returns the leftover index (0 for a valid proof). -/
partial def walk (p po ps i idx sc w : UInt64) : UInt64 :=
  if i == ps then after w idx
  else
    let w := putPrefix sc 1 w
    let other := p + po + i * 20
    let w := if (idx &&& 1) == 0 then
        let w := CU.copy (sc + 26) (sc + 1280) 20 w
        CU.copy (sc + 46) other 20 w
      else
        let w := CU.copy (sc + 26) other 20 w
        CU.copy (sc + 46) (sc + 1280) 20 w
    let w := Sha2.sha256Raw sc 66 (sc + 1280) w
    walk p po ps (i + 1) (idx >>> 1) sc w

/-- Merkle root of a parsed shred -> sc+1280 (32 bytes). 1 ok, 0 bad proof. -/
def merkleRoot (p inf sc w : UInt64) : UInt64 :=
  let po := load64 (inf + 112) w
  let ps := load64 (inf + 40) po
  let idx := load64 (inf + 56) ps
  let w := putPrefix sc 0 idx
  let w := CU.copy (sc + 26) (p + 64) (po - 64) w
  let w := Sha2.sha256Raw sc (po - 38) (sc + 1280) w
  let r := walk p po ps 0 idx sc w
  if r == 0 then after r 1 else after r 0

/-- Parse + Merkle root + leader signature (strict, as Agave's
    Signature::verify) over the root. 1 iff the shred is valid and signed by
    leaderPk. vb is ed25519 scratch (4096 bytes). -/
def verify (p len leaderPk inf sc vb w : UInt64) : UInt64 :=
  let ok := parse p len inf w
  if ok == 0 then after ok 0
  else
    let ok := merkleRoot p inf sc ok
    if ok == 0 then after ok 0
    else Ed.verifyStrict leaderPk (sc + 1280) 32 p vb ok

end Shred
