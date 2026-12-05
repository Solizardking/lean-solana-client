/-
# Post-quantum agent authority: Winternitz one-time signatures

Parameter set (stated here, next to the spec):

* Winternitz width w = 16. Each message digit is a nibble, chain length 15.
* A message is three nibbles: a tag, and two payload nibbles.
* The checksum is `Σ (15 − dᵢ)` over those three digits, encoded as two nibbles
  (high, low). Five hash chains in total.
* The hash is a 32-bit mixer iterated as a chain, not SHA-256 and not Keccak,
  and not RFC 8391's w = 16 / 67-chain SHA-256 construction. It is also not the
  Solana-vault w = 256 / 34-chain construction. The mixer is small enough for
  the Lean kernel to evaluate sign and verify.

Moving funds and performing an action both go through `verifyChains` on a fresh
public key. Success appends the key id to `used`. The same key then rejects a
replay and a second distinct message. An Ed25519-shaped 64-byte blob is not a
chain signature and is rejected. This module has no Ed25519 verifier.
-/

namespace Metaplex.Winternitz

def modulus : Nat := 4294967296

/-- One round of the 32-bit chain hash. -/
def H (x : Nat) : Nat :=
  let x := (x + 0x9E3779B9) % modulus
  let x := x ^^^ (x >>> 16)
  let x := (x * 0x85EBCA6B) % modulus
  x ^^^ (x >>> 13)

/-- `hashN n x` is H applied n times. `hashN 0` is the identity. -/
def hashN : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => H (hashN n x)

def chainEnd : Nat := 15

def publicChain (secret : Nat) : Nat :=
  hashN chainEnd secret

def checksum (digits : List Nat) : Nat :=
  digits.foldl (init := 0) fun acc d => acc + (chainEnd - d)

/-- Three message nibbles plus two checksum nibbles. -/
def allDigits (msg : List Nat) : List Nat :=
  let c := checksum msg
  msg ++ [c / 16, c % 16]

def signChains (secrets digits : List Nat) : List Nat :=
  List.zipWith (fun sk d => hashN d sk) secrets digits

def publicChains (secrets : List Nat) : List Nat :=
  secrets.map publicChain

def verifyChains (publics signatures digits : List Nat) : Bool :=
  match publics, signatures, digits with
  | [], [], [] => true
  | pk :: pks, sig :: sigs, d :: ds =>
      d < 16 && hashN (chainEnd - d) sig == pk && verifyChains pks sigs ds
  | _, _, _ => false

structure SecretKey where
  id : Nat
  chains : List Nat
  deriving DecidableEq, Repr

structure PublicKey where
  id : Nat
  chains : List Nat
  deriving DecidableEq, Repr

def toPublic (sk : SecretKey) : PublicKey :=
  { id := sk.id, chains := publicChains sk.chains }

def signKey (sk : SecretKey) (msg : List Nat) : List Nat :=
  signChains sk.chains (allDigits msg)

structure PqAgent where
  funds : Nat
  actions : List Nat
  used : List Nat
  deriving DecidableEq, Repr

inductive PqErr where
  | badSig
  | consumed
  | insufficient
  | badAmount
  deriving DecidableEq, Repr

def moveDigits (amount dest : Nat) : List Nat :=
  [0, amount, dest]

def actionDigits (actionId : Nat) : List Nat :=
  [1, actionId, 0]

def authorize (a : PqAgent) (pk : PublicKey) (digits : List Nat) (sig : List Nat)
    (next : PqAgent) : Except PqErr PqAgent :=
  if a.used.any fun id => id == pk.id then .error .consumed
  else if !verifyChains pk.chains sig digits then .error .badSig
  else .ok { next with used := pk.id :: a.used }

/-- Fund move. Succeeds only under a valid Winternitz signature, then consumes the key.
    `amount` and `dest` must fit in one nibble so the signed digits are the amounts. -/
def moveFunds (a : PqAgent) (pk : PublicKey) (sig : List Nat) (amount dest : Nat) :
    Except PqErr PqAgent :=
  if amount ≥ 16 || dest ≥ 16 then .error .badAmount
  else if amount > a.funds then .error .insufficient
  else
    authorize a pk (allDigits (moveDigits amount dest)) sig
      { a with funds := a.funds - amount }

/-- Agent action. Same one-time Winternitz gate as `moveFunds`. -/
def performAction (a : PqAgent) (pk : PublicKey) (sig : List Nat) (actionId : Nat) :
    Except PqErr PqAgent :=
  if actionId ≥ 16 then .error .badAmount
  else
    authorize a pk (allDigits (actionDigits actionId)) sig
      { a with actions := a.actions ++ [actionId] }

/-! Keys and messages used by the theorems. Secrets never enter `moveFunds`. -/

def keyFund : SecretKey := { id := 1, chains := [11, 22, 33, 44, 55] }
def keyAct : SecretKey := { id := 2, chains := [2, 4, 6, 8, 10] }
def keyOnce : SecretKey := { id := 3, chains := [7, 9, 13, 17, 19] }

def startAgent : PqAgent := { funds := 20, actions := [], used := [] }

def fundAmount : Nat := 4
def fundDest : Nat := 7
def actionId : Nat := 9
def onceAction : Nat := 3
def onceActionNext : Nat := 4

def fundSig : List Nat := signKey keyFund (moveDigits fundAmount fundDest)
def actSig : List Nat := signKey keyAct (actionDigits actionId)
def onceSig : List Nat := signKey keyOnce (actionDigits onceAction)
def onceSigNext : List Nat := signKey keyOnce (actionDigits onceActionNext)
def fundSigOther : List Nat := signKey keyFund (moveDigits 5 fundDest)

/-- 64-byte blob, the size of an Ed25519 signature. Not a Winternitz chain sig. -/
def ed25519SigShape : List Nat := List.replicate 64 1

def fundThenAction : Except PqErr PqAgent :=
  match moveFunds startAgent (toPublic keyFund) fundSig fundAmount fundDest with
  | .error e => .error e
  | .ok a => performAction a (toPublic keyAct) actSig actionId

def replayFund : Except PqErr PqAgent :=
  match moveFunds startAgent (toPublic keyFund) fundSig fundAmount fundDest with
  | .error e => .error e
  | .ok a => moveFunds a (toPublic keyFund) fundSig fundAmount fundDest

def secondFundMessage : Except PqErr PqAgent :=
  match moveFunds startAgent (toPublic keyFund) fundSig fundAmount fundDest with
  | .error e => .error e
  | .ok a => moveFunds a (toPublic keyFund) fundSigOther 5 fundDest

def onceThenAgain : Except PqErr PqAgent :=
  match performAction startAgent (toPublic keyOnce) onceSig onceAction with
  | .error e => .error e
  | .ok a => performAction a (toPublic keyOnce) onceSigNext onceActionNext

def freshOnce : Except PqErr PqAgent :=
  performAction startAgent (toPublic keyOnce) onceSig onceAction

def ed25519Rejected : Except PqErr PqAgent :=
  moveFunds startAgent (toPublic keyFund) ed25519SigShape fundAmount fundDest

def badSigRejected : Except PqErr PqAgent :=
  moveFunds startAgent (toPublic keyFund) [0, 0, 0, 0, 0] fundAmount fundDest

end Metaplex.Winternitz
