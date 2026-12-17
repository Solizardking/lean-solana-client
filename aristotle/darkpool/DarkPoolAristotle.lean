/-! # DarkPoolAristotle.lean — Aristotle proof-API trial file (PREP ONLY)

    Self-contained Lean 4 file carrying the Dark Pool model from
    `Poc/DarkPool.lean` (lean-solana-client, branch `poc-darkpool`)
    with its seven hardest theorems stated with `sorry` for
    Aristotle's proof search to attempt.

    PROVENANCE / HONESTY:
    - Every definition below is a verbatim copy of the shipped
      model: the SHA-256 block is `Poc/Airdrop.lean`'s portable
      implementation; the rest is `Poc/DarkPool.lean`'s model
      (types, commitment encoding, matcher, settlement gate,
      accounting), extracted mechanically and re-checked by
      elaborating this file.
    - In the shipped module, ALL seven theorems are proved with
      zero `sorry` and zero `native_decide` (kernel-checked by
      `lake build`). The `sorry`s here are deliberate: this file
      measures whether Aristotle can RE-DERIVE the proofs, which
      is the established trial shape for the proof API.
    - This file is NOT part of the build. It lives in
      `aristotle/darkpool/` and is never imported by the client.
    - Toolchain: Lean v4.36.0 (the client's pin).
    - No submission has been made. See `README.md` in this folder.
-/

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

def shaH0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19 ]

def getU32 (a : Array UInt32) (i : Nat) : UInt32 := (a[i]?).getD 0

def getU8 (a : Array UInt8) (i : Nat) : UInt8 := (a[i]?).getD 0

def rotr32 (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def shaPad (data : ByteArray) : Array UInt8 :=
  let bitLen : Nat := data.size * 8
  let rem : Nat := (data.size + 1) % 64
  let zeros : Nat := if rem ≤ 56 then 56 - rem else 56 + 64 - rem
  let lenBytes : List UInt8 :=
    (List.range 8).map fun i => ((bitLen / 256 ^ (7 - i)) % 256).toUInt8
  (data.data.toList ++ [0x80] ++ List.replicate zeros 0 ++ lenBytes).toArray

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

def wordBytesBE (w : UInt32) : ByteArray :=
  ⟨#[(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]⟩

def sha256 (data : ByteArray) : ByteArray :=
  let padded : Array UInt8 := shaPad data
  let blocks : Nat := padded.size / 64
  let h : Array UInt32 := (List.range blocks).foldl
    (fun state b => shaCompress state (padded.extract (b * 64) (b * 64 + 64)))
    shaH0
  h.foldl (fun acc word => acc ++ wordBytesBE word) ByteArray.empty

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n + 87)

def toHex (ba : ByteArray) : String :=
  ba.data.foldl (fun acc b =>
    acc ++ String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]) ""

def bytesEq (a b : ByteArray) : Bool := toHex a == toHex b

inductive Side where
  | buy
  | sell
deriving DecidableEq, Repr

def sideCode : Side → Nat
  | .buy => 0
  | .sell => 1

def sideByte : Side → UInt8
  | .buy => 0
  | .sell => 1

structure Order where
  id : Nat
  user : Nat
  side : Side
  sellAmt : Nat
  minBuy : Nat
  expiresAt : Nat
  seq : Nat
  filledSell : Nat := 0
  filledBuy : Nat := 0
deriving DecidableEq, Repr

def valid (o : Order) : Bool :=
  0 < o.sellAmt && 0 < o.minBuy

def remainingSell (o : Order) : Nat :=
  o.sellAmt - o.filledSell

def remainingBase (o : Order) : Nat :=
  match o.side with
  | .sell => o.sellAmt - o.filledSell
  | .buy => o.minBuy - o.filledBuy

def active (o : Order) (now : Nat) : Bool :=
  valid o && now < o.expiresAt && 0 < remainingSell o && 0 < remainingBase o

def rateNum (o : Order) : Nat :=
  match o.side with
  | .sell => o.minBuy
  | .buy => o.sellAmt

def rateDen (o : Order) : Nat :=
  match o.side with
  | .sell => o.sellAmt
  | .buy => o.minBuy

def crosses (s b : Order) : Bool :=
  s.minBuy * b.minBuy ≤ b.sellAmt * s.sellAmt

def crossesPair (a b : Order) : Bool :=
  match a.side, b.side with
  | .sell, .buy => crosses a b
  | .buy, .sell => crosses b a
  | _, _ => false

def orderFields (o : Order) : List Nat :=
  [o.id, o.user, sideCode o.side, o.sellAmt, o.minBuy, o.expiresAt]

def preimage (o : Order) (salt : ByteArray) : List Nat :=
  orderFields o ++ salt.data.toList.map (·.toNat)

def le64 (n : Nat) : ByteArray :=
  ⟨((List.range 8).map (fun i => UInt8.ofNat ((n >>> (8 * i)) % 256))).toArray⟩

def encodeOrder (o : Order) (salt : ByteArray) : ByteArray :=
  le64 o.id ++ le64 o.user ++ ⟨#[sideByte o.side]⟩ ++ le64 o.sellAmt ++
    le64 o.minBuy ++ le64 o.expiresAt ++ salt

def commitOf (o : Order) (salt : ByteArray) : ByteArray :=
  sha256 (encodeOrder o salt)

structure Fill where
  sellId : Nat
  buyId : Nat
  baseQty : Nat
  quoteQty : Nat
deriving DecidableEq, Repr

def applyFill (o : Order) (f : Fill) : Order :=
  match o.side with
  | .sell => { o with filledSell := o.filledSell + f.baseQty,
                      filledBuy := o.filledBuy + f.quoteQty }
  | .buy => { o with filledSell := o.filledSell + f.quoteQty,
                     filledBuy := o.filledBuy + f.baseQty }

def quoteAt (maker : Order) (q : Nat) : Nat :=
  match maker.side with
  | .sell => (q * maker.minBuy + maker.sellAmt - 1) / maker.sellAmt
  | .buy => q * maker.sellAmt / maker.minBuy

def matchStep (now : Nat) (inc c : Order) : Order × Order × Option Fill :=
  if c.side = inc.side then (inc, c, none)
  else if !(active c now && active inc now) then (inc, c, none)
  else if !crossesPair inc c then (inc, c, none)
  else
    let q := min (remainingBase inc) (remainingBase c)
    let qq := quoteAt c q
    let f : Fill := if inc.side = .buy
      then ⟨c.id, inc.id, q, qq⟩ else ⟨inc.id, c.id, q, qq⟩
    (applyFill inc f, applyFill c f, some f)

def matchList (now : Nat) (inc : Order) : List Order → Order × List Order × List Fill
  | [] => (inc, [], [])
  | c :: cs =>
      let (inc₁, c₁, f) := matchStep now inc c
      let (inc₂, cs₂, fs) := matchList now inc₁ cs
      (inc₂, c₁ :: cs₂, match f with | some f => f :: fs | none => fs)

def matchFill (inc c : Order) : Fill :=
  let q := min (remainingBase inc) (remainingBase c)
  let qq := quoteAt c q
  if inc.side = .buy then ⟨c.id, inc.id, q, qq⟩ else ⟨inc.id, c.id, q, qq⟩

inductive Status where
  | active | settled | cancelled
deriving DecidableEq, Repr

structure Commitment where
  user : Nat
  hash : ByteArray
  ts : Nat
  settledSell : Nat
  status : Status

structure Receipt where
  id : Nat
  sellId : Nat
  buyId : Nat
  baseQty : Nat
  quoteQty : Nat
  batchHash : ByteArray

structure State where
  commits : List (Nat × Commitment)
  book : List Order
  reveals : List (Nat × ByteArray)
  baseBal : List (Nat × Nat)
  quoteBal : List (Nat × Nat)
  receipts : List Receipt
  nextSeq : Nat

def balOf : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (k, v) :: t, u => if k = u then v else balOf t u

def addBal : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], u, n => [(u, n)]
  | (k, v) :: t, u, n => if k = u then (k, v + n) :: t else (k, v) :: addBal t u n

def subBal : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], _, _ => []
  | (k, v) :: t, u, n => if k = u then (k, v - n) :: t else (k, v) :: subBal t u n

def sumBal : List (Nat × Nat) → Nat
  | [] => 0
  | (_, v) :: t => v + sumBal t

def findOrder : List Order → Nat → Option Order
  | [], _ => none
  | o :: os, id => if o.id = id then some o else findOrder os id

def updateOrder : List Order → Order → List Order
  | [], _ => []
  | o :: os, o' => if o.id = o'.id then o' :: os else o :: updateOrder os o'

def findCommit : List (Nat × Commitment) → Nat → Option Commitment
  | [], _ => none
  | (k, c) :: t, id => if k = id then some c else findCommit t id

def updateCommit (cs : List (Nat × Commitment)) (id : Nat)
    (c : Commitment) : List (Nat × Commitment) :=
  cs.map (fun p => if p.1 = id then (id, c) else p)

def findSalt : List (Nat × ByteArray) → Nat → Option ByteArray
  | [], _ => none
  | (k, s) :: t, id => if k = id then some s else findSalt t id

def removeOrder : List Order → Nat → List Order
  | [], _ => []
  | o :: os, id => if o.id = id then os else o :: removeOrder os id

def contribBase (o : Order) : Nat :=
  if o.side = .sell then remainingSell o else 0

def contribQuote (o : Order) : Nat :=
  if o.side = .buy then remainingSell o else 0

def escrowBase : List Order → Nat
  | [] => 0
  | o :: os => contribBase o + escrowBase os

def escrowQuote : List Order → Nat
  | [] => 0
  | o :: os => contribQuote o + escrowQuote os

def totalBase (st : State) : Nat := sumBal st.baseBal + escrowBase st.book

def totalQuote (st : State) : Nat := sumBal st.quoteBal + escrowQuote st.book

def finalize (o : Order) : Order × Nat × Bool :=
  if remainingBase o = 0 || remainingSell o = 0
  then ({ o with filledSell := o.sellAmt }, remainingSell o, true)
  else (o, 0, false)

def verifyFill (s b : Order) (sc bc : Commitment) (ss bs : ByteArray)
    (sFill bFill now : Nat) : Bool :=
  s.side = .sell && b.side = .buy &&
  sc.status = .active && bc.status = .active &&
  sc.user = s.user && bc.user = b.user &&
  bytesEq (commitOf s ss) sc.hash && bytesEq (commitOf b bs) bc.hash &&
  now < s.expiresAt && now < b.expiresAt &&
  0 < sFill && 0 < bFill &&
  sFill + s.filledSell ≤ s.sellAmt && bFill + b.filledSell ≤ b.sellAmt &&
  sFill * s.minBuy ≤ bFill * s.sellAmt && bFill * b.minBuy ≤ sFill * b.sellAmt

def settleApply (st : State) (s b : Order) (sc bc : Commitment)
    (sFill bFill : Nat) : State :=
  let f : Fill := ⟨s.id, b.id, sFill, bFill⟩
  let s1 := applyFill s f
  let b1 := applyFill b f
  let sc' : Commitment := { sc with settledSell := sc.settledSell + sFill, status := if (finalize s1).2.2 then .settled else .active }
  let bc' : Commitment := { bc with settledSell := bc.settledSell + bFill, status := if (finalize b1).2.2 then .settled else .active }
  { st with
    book := updateOrder (updateOrder st.book (finalize s1).1) (finalize b1).1,
    commits := updateCommit (updateCommit st.commits s.id sc') b.id bc',
    baseBal := addBal (addBal st.baseBal b.user sFill) s.user (finalize s1).2.1,
    quoteBal := addBal (addBal st.quoteBal s.user bFill) b.user (finalize b1).2.1,
    receipts := st.receipts ++ [⟨st.receipts.length, s.id, b.id, sFill, bFill,
        sha256 (le64 s.id ++ le64 b.id ++ le64 sFill ++ le64 bFill)⟩] }

def settle (st : State) (sellId buyId sFill bFill now : Nat) : Option State :=
  match findOrder st.book sellId, findOrder st.book buyId,
      findCommit st.commits sellId, findCommit st.commits buyId,
      findSalt st.reveals sellId, findSalt st.reveals buyId with
  | some s, some b, some sc, some bc, some ss, some bs =>
      if verifyFill s b sc bc ss bs sFill bFill now
      then some (settleApply st s b sc bc sFill bFill)
      else none
  | _, _, _, _, _, _ => none

def orderInvariant (o : Order) : Prop :=
  o.filledSell ≤ o.sellAmt ∧ o.filledBuy * o.sellAmt ≥ o.filledSell * o.minBuy

def commitOrder (st : State) (o : Order) (salt : ByteArray) (now : Nat) :
    Option State :=
  if valid o && findOrder st.book o.id = none &&
      findCommit st.commits o.id = none &&
      (if o.side = .sell then balOf st.baseBal o.user
       else balOf st.quoteBal o.user) ≥ o.sellAmt
  then
    some { st with
      book := st.book ++ [{ o with seq := st.nextSeq, filledSell := 0, filledBuy := 0 }],
      commits := st.commits ++ [(o.id, ⟨o.user, commitOf o salt, now, 0,
        .active⟩)],
      reveals := st.reveals ++ [(o.id, salt)],
      baseBal := if o.side = .sell then subBal st.baseBal o.user o.sellAmt
                 else st.baseBal,
      quoteBal := if o.side = .buy then subBal st.quoteBal o.user o.sellAmt
                  else st.quoteBal,
      nextSeq := st.nextSeq + 1 }
  else none

def cancelOrder (st : State) (id : Nat) (caller : Nat) : Option State :=
  match findOrder st.book id, findCommit st.commits id with
  | some o, some c =>
      if c.user = caller && c.status = .active then
        some { st with
          book := removeOrder st.book id,
          commits := updateCommit st.commits id { c with status := .cancelled },
          baseBal := if o.side = .sell then
              addBal st.baseBal o.user (remainingSell o) else st.baseBal,
          quoteBal := if o.side = .buy then
              addBal st.quoteBal o.user (remainingSell o) else st.quoteBal }
      else none
  | _, _ => none

def candLe (a b : Order) : Bool :=
  (a.minBuy * b.sellAmt < b.minBuy * a.sellAmt) ||
  (a.minBuy * b.sellAmt = b.minBuy * a.sellAmt && a.seq ≤ b.seq)

def bestOf : Order → List Order → Order
  | x, [] => x
  | x, y :: ys => bestOf (if candLe y x then y else x) ys

def SortedBy (r : Order → Order → Bool) : List Order → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => r a b = true ∧ SortedBy r (b :: t)

def eraseFirst : List Order → Order → List Order
  | [], _ => []
  | x :: xs, a => if a = x then xs else x :: eraseFirst xs a

def sortCandsF : Nat → List Order → List Order
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs =>
      bestOf x xs :: sortCandsF n (eraseFirst (x :: xs) (bestOf x xs))

def sortCands (l : List Order) : List Order := sortCandsF l.length l

def applyFills (st : State) (now : Nat) : List Fill → State
  | [] => st
  | f :: fs => applyFills (match settle st f.sellId f.buyId f.baseQty
      f.quoteQty now with
      | some st' => st' | none => st) now fs

def submitOrder (st : State) (o : Order) (salt : ByteArray) (now : Nat) :
    Option State :=
  match commitOrder st o salt now with
  | none => none
  | some st₁ =>
      let o₁ : Order := { o with seq := st.nextSeq, filledSell := 0, filledBuy := 0 }
      let cands := sortCands (st₁.book.filter
        (fun x => x.side ≠ o.side && x.id ≠ o.id))
      let (_, _, fs) := matchList now o₁ cands
      some (applyFills st₁ now fs)

/-! ## Trial targets — proved in `Poc/DarkPool.lean`; `sorry` here. -/

/-- T1. The commitment encoding is injective: equal preimages give
    equal committed fields and equal salt bytes. -/
theorem preimage_inj {o o' : Order} {s s' : ByteArray}
    (h : preimage o s = preimage o' s') :
    o.id = o'.id ∧ o.user = o'.user ∧ o.side = o'.side ∧
    o.sellAmt = o'.sellAmt ∧ o.minBuy = o'.minBuy ∧
    o.expiresAt = o'.expiresAt ∧
    s.data.toList.map (·.toNat) = s'.data.toList.map (·.toNat) := sorry

/-- T2. The settlement gate, decomposed: all sixteen checks as
    propositions. -/
theorem verifyFill_facts {s b : Order} {sc bc : Commitment}
    {ss bs : ByteArray} {sFill bFill now : Nat}
    (h : verifyFill s b sc bc ss bs sFill bFill now = true) :
    s.side = .sell ∧ b.side = .buy ∧
    sc.status = .active ∧ bc.status = .active ∧
    sc.user = s.user ∧ bc.user = b.user ∧
    bytesEq (commitOf s ss) sc.hash = true ∧
    bytesEq (commitOf b bs) bc.hash = true ∧
    now < s.expiresAt ∧ now < b.expiresAt ∧
    0 < sFill ∧ 0 < bFill ∧
    sFill + s.filledSell ≤ s.sellAmt ∧ bFill + b.filledSell ≤ b.sellAmt ∧
    sFill * s.minBuy ≤ bFill * s.sellAmt ∧
    bFill * b.minBuy ≤ sFill * b.sellAmt := sorry

/-- T3. Settlement conservation: no base or quote is created or
    destroyed across a settlement (escrow + refunds included). -/
theorem settle_conservation {st : State} {sellId buyId sFill bFill now : Nat}
    {st' : State} (h : settle st sellId buyId sFill bFill now = some st') :
    totalBase st' = totalBase st ∧ totalQuote st' = totalQuote st := sorry

/-- T4. Every fill a matching pass proposes is positive and bounded
    by the incoming order's remaining base quantity. -/
theorem matchList_fills_bounded {now : Nat} {inc : Order} :
    ∀ (cs : List Order) (inc' : Order) (cs' : List Order) (fs : List Fill),
    matchList now inc cs = (inc', cs', fs) →
    ∀ f ∈ fs, 0 < f.baseQty ∧ f.baseQty ≤ remainingBase inc := sorry

/-- T5. No-skip: after a matching pass, if the incoming order is
    still active, every still-active opposite-side order left in
    the book fails to cross it. -/
theorem matchList_no_skip {now : Nat} {inc : Order} :
    ∀ (cs : List Order) (inc' : Order) (cs' : List Order) (fs : List Fill),
    matchList now inc cs = (inc', cs', fs) →
    active inc' now = true →
    ∀ c' ∈ cs', c'.side ≠ inc'.side → active c' now = true →
    crossesPair inc' c' = false := sorry

/-- T6. The candidate sort produces a list sorted by the priority
    key (for orders with positive sell amounts). -/
theorem sortCands_sorted {l : List Order}
    (hv : ∀ z ∈ l, 0 < z.sellAmt) : SortedBy candLe (sortCands l) := sorry

/-- T7. Whole-submission conservation: committing an order, matching
    it, and settling the resulting fills conserves both totals. -/
theorem submitOrder_conservation {st : State} {o : Order}
    {salt : ByteArray} {now : Nat} {st' : State}
    (h : submitOrder st o salt now = some st') :
    totalBase st' = totalBase st ∧ totalQuote st' = totalQuote st := sorry
