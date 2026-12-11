import Lean
open Lean

namespace LaunchWitness

def curveProgram := "Ce7VhHqg6URfPTLqQHafQuZ2GVjE7mbys2Tq2H8kHvxn"
def canonicalGlobal := "8qZ3ESEj6cKEfRqm83sK9FKL6ErHWpSAqa1m47JcckHC"
def systemProgram := "11111111111111111111111111111111"
def splToken := "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"

structure Witness where
  program : String
  globalAccount : String
  curve : String
  creator : String
  mint : String
  custody : String
  authority : String
  system : String
  tokenProgram : String
  custodyMint : String
  custodyOwner : String
  custodyProgram : String
  signerKeys : List String
  writableKeys : List String
  deriving FromJson

def roles (w : Witness) : List String :=
  [w.curve, w.globalAccount, w.creator, w.mint, w.custody, w.authority, w.system, w.tokenProgram]

def Rules (w : Witness) : Prop :=
  w.program = curveProgram ∧ w.globalAccount = canonicalGlobal ∧
  w.system = systemProgram ∧ w.tokenProgram = splToken ∧
  (roles w).Nodup ∧
  w.creator ∈ w.signerKeys ∧ w.curve ∈ w.signerKeys ∧ w.custody ∈ w.signerKeys ∧
  w.curve ∈ w.writableKeys ∧ w.mint ∈ w.writableKeys ∧
  w.custody ∈ w.writableKeys ∧ w.authority ∈ w.writableKeys ∧
  w.custodyMint = w.mint ∧ w.custodyOwner = w.authority ∧
  w.custodyProgram = splToken

instance (w : Witness) : Decidable (Rules w) := by
  unfold Rules
  infer_instance

def check (w : Witness) : Bool := decide (Rules w)

theorem check_sound (w : Witness) (h : check w = true) : Rules w :=
  of_decide_eq_true h

#print axioms check_sound

end LaunchWitness

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: lean --run LaunchWitness.lean WITNESS.json"; return 2
  let raw ← IO.FS.readFile file
  match Json.parse raw >>= (fromJson? : Json → Except String LaunchWitness.Witness) with
  | .error e => IO.eprintln e; return 2
  | .ok w =>
    if LaunchWitness.check w then
      IO.println "PASS: Curve v2 standard SPL browser launch witness"
      return 0
    else
      IO.eprintln "REJECT: Curve v2 browser launch rules"
      return 1
