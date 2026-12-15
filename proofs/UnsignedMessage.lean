import Std
namespace UnsignedMessageSpec
def amountLE (n : Nat) : List Nat :=
  (List.range 8).map (fun i => (n / 256^i) % 256)
def message (p r h : List Nat) (n : Nat) : List Nat :=
  [1,0,1,3] ++ p ++ r ++ List.replicate 32 0 ++ h ++
    [1,2,2,0,1,12,2,0,0,0] ++ amountLE n
theorem amount_length (n : Nat) : (amountLE n).length = 8 := by simp [amountLE]
theorem message_length (p r h : List Nat) (n : Nat)
    (hp : p.length = 32) (hr : r.length = 32) (hh : h.length = 32) :
    (message p r h n).length = 150 := by simp [message, amountLE, hp, hr, hh]
theorem amount_zero : amountLE 0 = [0,0,0,0,0,0,0,0] := by decide
theorem amount_one : amountLE 1 = [1,0,0,0,0,0,0,0] := by decide
#print axioms amount_length
#print axioms message_length
#print axioms amount_zero
#print axioms amount_one
end UnsignedMessageSpec
