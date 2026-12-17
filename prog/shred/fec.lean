-- prog/shred/fec.lean -- Reed–Solomon erasure recovery over GF(2^8) for a
-- single 32:32 FEC set (P3 shreds; PHASE3-SHREDS.md "Next slices" 1: the
-- Lean port of the bounded offline reference in
-- scripts/shred_replay_fixture.py, whose generator and field arithmetic
-- this mirrors exactly).
--
-- Field: GF(2^8) with polynomial x^8 + x^4 + x^3 + x^2 + 1 (0x11D), the
-- same field Agave's Reed–Solomon coding uses. The generator matrix is the
-- systematic Vandermonde of the Python reference: V[i][j] = i^j, made
-- systematic as V * inverse(V[:32]), so rows 0..31 are the identity and
-- recovery from any 32 distinct shards is one matrix inversion plus one
-- matrix product, all over GF(2^8).
--
-- Bounded like the reference: one FEC set, 32 data + 32 coding shards of
-- one caller-supplied width (923 bytes for the pinned Agave fixture: data
-- payload[64..987], code payload[89..1012]). No shred parsing, leader or
-- Merkle verification, entry reassembly or networking here — callers pass
-- shards they have already verified (Shred.verify) plus each shard's
-- erasure index (Shred.parse's shard-index cell).
--
-- ctx is a caller-allocated 8192-byte workspace, (re)built by `init`:
--   +0    exp table, 255 bytes        +256  log table, 256 bytes
--   +512  generator rows, 64*32 B     +4096 augmented matrix, 32 rows*64 B
--   +6144 inverse(V[:32]) at init     +7168 selected shard ptrs, 32 u64s
--   +7424 scratch Vandermonde row     +7480 scratch cells

namespace ShredFec

/-- exp/log tables and generator rows are built once per ctx. -/
partial def buildExp (ctx i x w : UInt64) : UInt64 :=
  let w := store8 (ctx + i) x w
  let w := store8 (ctx + 256 + x) i w
  if i == 254 then w
  else
    let x2 := x <<< 1
    buildExp ctx (i + 1) (if x2 &&& 0x100 != 0 then x2 ^^^ 0x11D else x2) w

def gfMul (ctx a b w : UInt64) : UInt64 :=
  if a == 0 || b == 0 then after w 0
  else
    let la := load8 (ctx + 256 + a) w
    let lb := load8 (ctx + 256 + b) la
    load8 (ctx + (la + lb) % 255) lb

/-- a != 0 (callers only invert pivots and Vandermonde entries). -/
def gfInv (ctx a w : UInt64) : UInt64 :=
  let la := load8 (ctx + 256 + a) w
  load8 (ctx + (255 - la) % 255) la

/-- Vandermonde entry i^j in GF(2^8); 0^0 = 1, 0^j = 0 for j > 0. -/
def vEntry (ctx i j w : UInt64) : UInt64 :=
  if j == 0 then after w 1
  else if i == 0 then after w 0
  else
    let li := load8 (ctx + 256 + i) w
    load8 (ctx + (li * j) % 255) li

partial def swapRows (base r1 r2 c w : UInt64) : UInt64 :=
  if c >= 64 || r1 == r2 then w
  else
    let x := load8 (base + r1 * 64 + c) w
    let y := load8 (base + r2 * 64 + c) x
    let w := store8 (base + r1 * 64 + c) y y
    let w := store8 (base + r2 * 64 + c) x w
    swapRows base r1 r2 (c + 1) w

partial def scaleRow (ctx base r f c w : UInt64) : UInt64 :=
  if c >= 64 then w
  else
    let x := load8 (base + r * 64 + c) w
    let p := gfMul ctx x f x
    let w := store8 (base + r * 64 + c) p p
    scaleRow ctx base r f (c + 1) w

partial def elimRow (ctx base r i f c w : UInt64) : UInt64 :=
  if c >= 64 then w
  else
    let x := load8 (base + r * 64 + c) w
    let y := load8 (base + i * 64 + c) x
    let p := gfMul ctx y f y
    let w := store8 (base + r * 64 + c) (x ^^^ p) p
    elimRow ctx base r i f (c + 1) w

partial def elimRows (ctx base i r w : UInt64) : UInt64 :=
  if r >= 32 then w
  else if r == i then elimRows ctx base i (r + 1) w
  else
    let f := load8 (base + r * 64 + i) w
    if f == 0 then elimRows ctx base i (r + 1) f
    else
      let w := elimRow ctx base r i f 0 f
      elimRows ctx base i (r + 1) w

/-- First row >= j with a nonzero byte in column i of the augmented
    matrix; 32 if there is none (the matrix is singular). -/
partial def findPivot (base i j w : UInt64) : UInt64 :=
  if j >= 32 then after w 32
  else
    let x := load8 (base + j * 64 + i) w
    if x != 0 then after x j else findPivot base i (j + 1) x

/-- Gauss–Jordan inversion of the 32x32 left half of the augmented matrix
    at ctx+4096 (rows of 64 bytes: matrix ‖ identity in, inverse ‖
    identity out). 1 ok, 0 singular. Mirrors `invert` in the reference. -/
partial def invert (ctx i w : UInt64) : UInt64 :=
  if i >= 32 then after w 1
  else
    let piv := findPivot (ctx + 4096) i i w
    if piv == 32 then after piv 0
    else
      let w := swapRows (ctx + 4096) i piv 0 piv
      let pb := load8 (ctx + 4096 + i * 64 + i) w
      let inv := gfInv ctx pb pb
      let w := scaleRow ctx (ctx + 4096) i inv 0 inv
      let w := elimRows ctx (ctx + 4096) i 0 w
      invert ctx (i + 1) w

/-- Augmented matrix := V[:32] ‖ I, the setup for inverse(V[:32]). -/
partial def fillAugV (ctx i j w : UInt64) : UInt64 :=
  if i >= 32 then w
  else if j >= 64 then fillAugV ctx (i + 1) 0 w
  else
    let v := if j < 32 then vEntry ctx i j w
             else after w (if i + 32 == j then 1 else 0)
    let w := store8 (ctx + 4096 + i * 64 + j) v v
    fillAugV ctx i (j + 1) w

partial def copyInv (ctx i j w : UInt64) : UInt64 :=
  if i >= 32 then w
  else if j >= 32 then copyInv ctx (i + 1) 0 w
  else
    let x := load8 (ctx + 4096 + i * 64 + 32 + j) w
    let w := store8 (ctx + 6144 + i * 32 + j) x x
    copyInv ctx i (j + 1) w

/-- rows[i][j] = sum_k V[i][k] * inverse(V[:32])[k][j], one entry. -/
partial def rowCombine (ctx i j k acc w : UInt64) : UInt64 :=
  if k >= 32 then store8 (ctx + 512 + i * 32 + j) acc w
  else
    let a := load8 (ctx + 7424 + k) w
    let b := load8 (ctx + 6144 + k * 32 + j) a
    let p := gfMul ctx a b b
    rowCombine ctx i j (k + 1) (acc ^^^ p) p

partial def buildRow (ctx i j w : UInt64) : UInt64 :=
  if j >= 32 then w
  else
    let w := rowCombine ctx i j 0 0 w
    buildRow ctx i (j + 1) w

partial def buildVrow (ctx i k w : UInt64) : UInt64 :=
  if k >= 32 then w
  else
    let v := vEntry ctx i k w
    let w := store8 (ctx + 7424 + k) v v
    buildVrow ctx i (k + 1) w

partial def buildRows (ctx i w : UInt64) : UInt64 :=
  if i >= 64 then w
  else
    let w := buildVrow ctx i 0 w
    let w := buildRow ctx i 0 w
    buildRows ctx (i + 1) w

/-- Build the tables and the 64 generator rows in ctx. 1 ok, 0 if the
    Vandermonde head is singular (it is not, for this field). -/
def init (ctx w : UInt64) : UInt64 :=
  let w := buildExp ctx 0 1 w
  let w := fillAugV ctx 0 0 w
  let ok := invert ctx 0 w
  if ok == 0 then after ok 0
  else
    let w := copyInv ctx 0 0 ok
    let w := buildRows ctx 0 w
    after w 1

/-- Every index < 64 and distinct. 1 ok, 0 invalid. -/
partial def validate (idxs n i bm w : UInt64) : UInt64 :=
  if i >= n then after w 1
  else
    let x := load64 (idxs + i * 8) w
    if x >= 64 then after x 0
    else if bm &&& (1 <<< x) != 0 then after x 0
    else validate idxs n (i + 1) (bm ||| (1 <<< x)) x

partial def bmOf (idxs n i bm w : UInt64) : UInt64 :=
  if i >= n then after w bm
  else
    let x := load64 (idxs + i * 8) w
    bmOf idxs n (i + 1) (bm ||| (1 <<< x)) x

partial def findPos (idxs s i w : UInt64) : UInt64 :=
  let x := load64 (idxs + i * 8) w
  if x == s then after x i else findPos idxs s (i + 1) x

/-- Augmented row cnt := generator row s ‖ unit row cnt. -/
partial def fillSelRow (ctx s cnt c w : UInt64) : UInt64 :=
  if c >= 64 then w
  else
    let v := if c < 32 then load8 (ctx + 512 + s * 32 + c) w
             else after w (if c - 32 == cnt then 1 else 0)
    let w := store8 (ctx + 4096 + cnt * 64 + c) v v
    fillSelRow ctx s cnt (c + 1) w

/-- Walk shard indices in ascending order, keeping the first 32 present:
    record each kept shard's address and generator row. Returns the count
    kept. This is the reference's `sorted(shards)[:32]` selection. -/
partial def select (ctx idxs shards n width s cnt bm w : UInt64) : UInt64 :=
  if s >= 64 then after w cnt
  else if bm &&& (1 <<< s) == 0 || cnt >= 32 then
    select ctx idxs shards n width (s + 1) cnt bm w
  else
    let pos := findPos idxs s 0 w
    let w := store64 (ctx + 7168 + cnt * 8) (shards + pos * width) pos
    let w := fillSelRow ctx s cnt 0 w
    select ctx idxs shards n width (s + 1) (cnt + 1) bm w

partial def combByte (ctx invRow b j acc w : UInt64) : UInt64 :=
  if j >= 32 then after w acc
  else
    let sp := load64 (ctx + 7168 + j * 8) w
    let x := load8 (sp + b) sp
    let c := load8 (invRow + j) x
    let p := gfMul ctx c x c
    combByte ctx invRow b (j + 1) (acc ^^^ p) p

partial def combRow (ctx invRow outRow width b w : UInt64) : UInt64 :=
  if b >= width then w
  else
    let acc := combByte ctx invRow b 0 0 w
    let w := store8 (outRow + b) acc acc
    combRow ctx invRow outRow width (b + 1) w

partial def combAll (ctx out width i w : UInt64) : UInt64 :=
  if i >= 32 then after w 1
  else
    let w := combRow ctx (ctx + 4096 + i * 64 + 32) (out + i * width) width 0 w
    combAll ctx out width (i + 1) w

/-- Recover the 32 data shards into out (32 * width bytes) from the n
    shards at `shards` (width bytes each, in the order of the u64 erasure
    indices at `idxs`). Any 32 distinct indices of the 64 suffice; extra
    shards are ignored beyond the first 32 in index order, as in the
    reference. Returns 1 on success, 0 — with no claim about out — when
    fewer than 32 distinct valid indices are supplied, an index is
    duplicated or >= 64, or the selected matrix is singular. -/
def recover (ctx idxs shards n width out w : UInt64) : UInt64 :=
  if n < 32 then after w 0
  else
    let ok := validate idxs n 0 0 w
    if ok == 0 then after ok 0
    else
      let bm := bmOf idxs n 0 0 ok
      let cnt := select ctx idxs shards n width 0 0 bm bm
      if cnt < 32 then after cnt 0
      else
        let ok := invert ctx 0 cnt
        if ok == 0 then after ok 0
        else combAll ctx out width 0 ok

end ShredFec
