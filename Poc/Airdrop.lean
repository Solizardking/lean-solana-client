/-!
# Compressed-airdrop PoC — `poc-airdrop`

A pure-Lean 4 proof of concept for a Light Protocol *compressed-token*
airdrop: the recipient list, its accounting, and a Merkle commitment with
inclusion proofs — the artifact you would anchor on-chain and hand to the
Light RPC layer.

## Honest boundary

On-chain compressed-token creation and minting requires the Light RPC +
validity-proof infrastructure (a Photon-style indexer, state trees managed
by the Light programs, and validity proofs served over RPC). **There is no
Lean client for any of that today**, and this PoC does not pretend
otherwise: it performs **no on-chain run**, creates no compressed mint, and
mints nothing. What it genuinely does, in portable Lean, is everything that
is Lean-possible around such an airdrop:

* validate the airdrop list (positive amounts, no duplicate addresses),
* account for it exactly (computed total = sum of amounts),
* commit to it with a SHA-256 Merkle tree, and
* generate and verify inclusion proofs for any recipient.

That commitment + proof bundle is precisely the off-chain artifact an
operator would anchor on-chain / feed to the Light RPC layer once a Lean
client for that layer exists.

## SHA-256 note

The SHA-256 below is a portable *reference* implementation written for this
PoC over `ByteArray` / `UInt32` operations. The repo's fast SHA-256 lives
in the `lsc`-compiled `prog/` stack and is **not importable from standard
Lean**, so it cannot be reused here. Correctness of this implementation is
anchored by the standard test vectors (empty string, `"abc"`, and the
56-byte two-block vector), all checked as PASS/FAIL lines in `test` mode.
Inputs in this PoC are small, so naive performance is fine.

## Merkle rule

* leaf = `sha256(addressBytes ‖ amountLE8)` (amount as 8 little-endian bytes)
* internal node = `sha256(left ‖ right)`
* **odd leaf: promoted unchanged** to the next level (not duplicated).
  A promoted leaf contributes no sibling step to its inclusion proof.

## Modes

* `poc-airdrop` / `poc-airdrop demo` / `poc-airdrop test` — all checks,
  one PASS/FAIL line per check, plus a summary.
* `poc-airdrop root` — recipient count, total, Merkle root (hex).
* `poc-airdrop prove <index>` — inclusion proof for that recipient.
-/

-- ============================================================================
-- SHA-256 (FIPS 180-4), portable reference implementation
-- ============================================================================

/-- Round constants K. -/
def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
  0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
  0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
  0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
  0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
  0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

/-- Initial hash state H₀. -/
def shaH0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19 ]

/-- Bounds-tolerant `UInt32` array read (0 outside the array). -/
def getU32 (a : Array UInt32) (i : Nat) : UInt32 := (a[i]?).getD 0

/-- Bounds-tolerant `UInt8` array read (0 outside the array). -/
def getU8 (a : Array UInt8) (i : Nat) : UInt8 := (a[i]?).getD 0

/-- Rotate-right on 32-bit words. -/
def rotr32 (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- FIPS 180-4 padding: `0x80`, zeros up to length ≡ 56 (mod 64), then the
    message bit-length as a 64-bit big-endian integer. -/
def shaPad (data : ByteArray) : Array UInt8 :=
  let bitLen : Nat := data.size * 8
  let rem : Nat := (data.size + 1) % 64
  let zeros : Nat := if rem ≤ 56 then 56 - rem else 56 + 64 - rem
  let lenBytes : List UInt8 :=
    (List.range 8).map fun i => ((bitLen / 256 ^ (7 - i)) % 256).toUInt8
  (data.data.toList ++ [0x80] ++ List.replicate zeros 0 ++ lenBytes).toArray

/-- One SHA-256 compression over a 64-byte block. -/
def shaCompress (h : Array UInt32) (block : Array UInt8) : Array UInt32 :=
  -- Message schedule, first 16 words straight from the block (big-endian).
  let w0 : Array UInt32 := (List.range 16).foldl (fun acc i =>
    acc.push (((getU8 block (4 * i)).toUInt32 <<< 24)
      ||| ((getU8 block (4 * i + 1)).toUInt32 <<< 16)
      ||| ((getU8 block (4 * i + 2)).toUInt32 <<< 8)
      ||| (getU8 block (4 * i + 3)).toUInt32)) #[]
  -- Message schedule, remaining 48 words.
  let w : Array UInt32 := (List.range' 16 48).foldl (fun acc i =>
    let s0 : UInt32 := rotr32 (getU32 acc (i - 15)) 7
      ^^^ rotr32 (getU32 acc (i - 15)) 18 ^^^ (getU32 acc (i - 15) >>> 3)
    let s1 : UInt32 := rotr32 (getU32 acc (i - 2)) 17
      ^^^ rotr32 (getU32 acc (i - 2)) 19 ^^^ (getU32 acc (i - 2) >>> 10)
    acc.push (getU32 acc (i - 16) + s0 + getU32 acc (i - 7) + s1)) w0
  -- 64 rounds over the working variables. `ch` is written in the
  -- complement-free form `g ⊕ (e ∧ (f ⊕ g))`, equal to `(e∧f) ⊕ (¬e∧g)`.
  let work : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
    (List.range 64).foldl (fun s t =>
      let (a, b, c, d, e, f, g, hh) := s
      let s1 : UInt32 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch : UInt32 := g ^^^ (e &&& (f ^^^ g))
      let t1 : UInt32 := hh + s1 + ch + getU32 shaK t + getU32 w t
      let s0 : UInt32 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj : UInt32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 : UInt32 := s0 + maj
      (t1 + t2, a, b, c, d + t1, e, f, g))
      (getU32 h 0, getU32 h 1, getU32 h 2, getU32 h 3,
       getU32 h 4, getU32 h 5, getU32 h 6, getU32 h 7)
  let (a, b, c, d, e, f, g, hh) := work
  #[getU32 h 0 + a, getU32 h 1 + b, getU32 h 2 + c, getU32 h 3 + d,
    getU32 h 4 + e, getU32 h 5 + f, getU32 h 6 + g, getU32 h 7 + hh]

/-- A 32-bit word as 4 big-endian bytes. -/
def wordBytesBE (w : UInt32) : ByteArray :=
  ⟨#[(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]⟩

/-- SHA-256 of a byte string, as a 32-byte `ByteArray`. -/
def sha256 (data : ByteArray) : ByteArray :=
  let padded : Array UInt8 := shaPad data
  let blocks : Nat := padded.size / 64
  let h : Array UInt32 := (List.range blocks).foldl
    (fun state b => shaCompress state (padded.extract (b * 64) (b * 64 + 64)))
    shaH0
  h.foldl (fun acc word => acc ++ wordBytesBE word) ByteArray.empty

/-- Lowercase hex digit for a nibble value 0–15. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n + 87)

/-- Lowercase hex encoding of a byte string. -/
def toHex (ba : ByteArray) : String :=
  ba.data.foldl (fun acc b =>
    acc ++ String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]) ""

/-- Byte-string equality via hex (avoids relying on a `BEq ByteArray`). -/
def bytesEq (a b : ByteArray) : Bool := toHex a == toHex b

-- ============================================================================
-- Airdrop list and accounting
-- ============================================================================

/-- One airdrop recipient: a Solana address (base58 string) and an amount
    in compressed-token base units. -/
structure Recipient where
  address : String
  amount  : Nat
  deriving DecidableEq, Repr

/-- The example airdrop list. All addresses are clearly-example
    all-same-digit placeholders — never real user wallets. -/
def recipients : List Recipient := [
  { address := "11111111111111111111111111111111", amount := 1000 },
  { address := "22222222222222222222222222222222", amount := 2500 },
  { address := "33333333333333333333333333333333", amount := 500 },
  { address := "44444444444444444444444444444444", amount := 750 },
  { address := "55555555555555555555555555555555", amount := 1250 } ]

/-- Computed total: the sum of all amounts. -/
def totalAmount (rs : List Recipient) : Nat :=
  rs.foldl (fun acc r => acc + r.amount) 0

/-- List validity: every amount > 0 and no duplicate addresses. -/
def validList (rs : List Recipient) : Bool :=
  rs.all (fun r => r.amount > 0)
    && (rs.map (·.address)).eraseDups.length == rs.length

-- ============================================================================
-- Merkle tree: commitment and inclusion proofs (odd leaf promoted)
-- ============================================================================

/-- Amount as 8 little-endian bytes. -/
def amountLE8 (n : Nat) : ByteArray :=
  ⟨((List.range 8).map fun i => ((n / 256 ^ i) % 256).toUInt8).toArray⟩

/-- Leaf hash: `sha256(addressBytes ‖ amountLE8)`. -/
def leafHash (r : Recipient) : ByteArray :=
  sha256 (r.address.toUTF8 ++ amountLE8 r.amount)

/-- Leaf hashes of the whole list, in order. -/
def leavesOf (rs : List Recipient) : List ByteArray := rs.map leafHash

/-- One pairing pass: hash adjacent pairs; a lone odd leaf is promoted
    unchanged (documented rule — it is *not* duplicated). -/
def pairUp : List ByteArray → List ByteArray
  | [] => []
  | [x] => [x]
  | x :: y :: rest => sha256 (x ++ y) :: pairUp rest

/-- Merkle root, by fuel-bounded level folding (fuel = leaf count, which
    always exceeds the tree height). -/
def rootGo : Nat → List ByteArray → ByteArray
  | 0, level => match level with
    | x :: _ => x
    | [] => ByteArray.empty
  | fuel + 1, level => match level with
    | [x] => x
    | [] => ByteArray.empty
    | _ => rootGo fuel (pairUp level)

/-- Merkle root of a recipient list. -/
def merkleRoot (rs : List Recipient) : ByteArray :=
  rootGo rs.length (leavesOf rs)

/-- One inclusion-proof step: the sibling hash and whether the sibling
    sits on the *left* of the running hash. -/
structure ProofStep where
  sibling       : ByteArray
  siblingIsLeft : Bool

/-- Proof collection, level by level. A promoted odd leaf has no sibling
    at that level and contributes no step. -/
def proofGo : Nat → List ByteArray → Nat → List ProofStep → List ProofStep
  | 0, _, _, acc => acc
  | fuel + 1, level, i, acc =>
    match level with
    | [] => acc
    | [_] => acc
    | _ =>
      let sibIdx : Nat := if i % 2 == 0 then i + 1 else i - 1
      let acc' : List ProofStep := match level[sibIdx]? with
        | some sib => acc ++ [{ sibling := sib, siblingIsLeft := i % 2 == 1 }]
        | none => acc
      proofGo fuel (pairUp level) (i / 2) acc'

/-- Inclusion proof for the recipient at `idx` (empty if out of range). -/
def inclusionProof (rs : List Recipient) (idx : Nat) : List ProofStep :=
  proofGo rs.length (leavesOf rs) idx []

/-- Verify an inclusion proof: fold the leaf up with the siblings and
    compare against the expected root. -/
def verifyProof (leaf : ByteArray) (proof : List ProofStep)
    (root : ByteArray) : Bool :=
  bytesEq
    (proof.foldl (fun cur step =>
      if step.siblingIsLeft then sha256 (step.sibling ++ cur)
      else sha256 (cur ++ step.sibling)) leaf)
    root

-- ============================================================================
-- Checks (repo culture: one PASS/FAIL line per check)
-- ============================================================================

/-- All checks as (name, outcome) pairs — pure, so `test` mode is just a
    printer over this list. -/
def allChecks : List (String × Bool) :=
  let root : ByteArray := merkleRoot recipients
  let leafAt : Nat → ByteArray := fun i =>
    match recipients[i]? with
    | some r => leafHash r
    | none => ByteArray.empty
  let dupList : List Recipient :=
    recipients ++ [{ address := "11111111111111111111111111111111", amount := 1 }]
  let zeroList : List Recipient :=
    [{ address := "66666666666666666666666666666666", amount := 0 }]
  [ ("sha256(\"\") matches the standard test vector",
      toHex (sha256 ByteArray.empty)
        == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("sha256(\"abc\") matches the standard test vector",
      toHex (sha256 "abc".toUTF8)
        == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    ("sha256(56-byte vector) matches (two-block padding edge)",
      toHex (sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8)
        == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
    ("airdrop list has 5 recipients", recipients.length == 5),
    ("every amount > 0", recipients.all (fun r => r.amount > 0)),
    ("no duplicate addresses",
      (recipients.map (·.address)).eraseDups.length == recipients.length),
    ("computed total = sum of amounts (accounting)",
      totalAmount recipients == (recipients.map (·.amount)).sum),
    ("computed total = 6000 base units (expected figure)",
      totalAmount recipients == 6000),
    ("validator accepts the example list", validList recipients),
    ("validator rejects a duplicate address", !validList dupList),
    ("validator rejects a zero amount", !validList zeroList),
    ("inclusion proof verifies for every index",
      (List.range recipients.length).all fun i =>
        verifyProof (leafAt i) (inclusionProof recipients i) root),
    ("tampered amount fails verification",
      match recipients[0]? with
      | some r => !verifyProof (leafHash { r with amount := r.amount + 1 })
          (inclusionProof recipients 0) root
      | none => false),
    ("wrong root fails verification",
      !verifyProof (leafAt 0) (inclusionProof recipients 0)
        (sha256 "not the airdrop root".toUTF8)) ]

/-- Run all checks: one PASS/FAIL line each, plus a summary. Returns
    whether everything passed. -/
def runTests : IO Bool := do
  let mut passed : Nat := 0
  for (name, ok) in allChecks do
    IO.println s!"{if ok then "PASS" else "FAIL"} {name}"
    if ok then passed := passed + 1
  IO.println s!"SUMMARY: {passed}/{allChecks.length} checks passed"
  return passed == allChecks.length

-- ============================================================================
-- CLI
-- ============================================================================

/-- `root` mode: recipient count, total, Merkle root hex. -/
def printRoot : IO Unit := do
  IO.println s!"recipients: {recipients.length}"
  IO.println s!"total: {totalAmount recipients}"
  IO.println s!"merkle root: {toHex (merkleRoot recipients)}"

/-- `prove <index>` mode: the leaf, each proof step, and a self-check. -/
def printProof (idx : Nat) : IO Unit := do
  match recipients[idx]? with
  | none =>
    IO.println s!"error: index {idx} out of range (0..{recipients.length - 1})"
  | some r =>
    let proof : List ProofStep := inclusionProof recipients idx
    let root : ByteArray := merkleRoot recipients
    IO.println s!"index: {idx}"
    IO.println s!"address: {r.address}"
    IO.println s!"amount: {r.amount}"
    IO.println s!"leaf: {toHex (leafHash r)}"
    IO.println s!"proof steps: {proof.length}"
    for (step, i) in proof.zipIdx do
      IO.println s!"  step {i}: sibling on \
        {if step.siblingIsLeft then "left" else "right"}: {toHex step.sibling}"
    IO.println s!"root: {toHex root}"
    IO.println s!"verifies: {verifyProof (leafHash r) proof root}"

/-- Demo + test driver. Lives under the `Poc.Airdrop` name (not as
    the root `main`) so modules importing `Poc.Airdrop` — e.g.
    `Poc.DarkPool`, which reuses this file's SHA-256 — never
    collide with its root `main`; the `poc-airdrop` exe root is
    the thin wrapper `Poc.AirdropExe` (same pattern as
    `Poc.AmmExe`). -/
def Poc.Airdrop.demoMain (args : List String) : IO Unit := do
  match args with
  | ["root"] => printRoot
  | ["prove", s] =>
    match s.toNat? with
    | some idx => printProof idx
    | none => IO.println s!"error: '{s}' is not a valid index"
  | [] | ["demo"] | ["test"] =>
    let ok ← runTests
    if !ok then IO.Process.exit 1
  | _ =>
    IO.println "usage: poc-airdrop [root | prove <index> | demo | test]"
