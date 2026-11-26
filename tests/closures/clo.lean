namespace Clo
@[noinline] def twice (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)
@[noinline] def add3 (a b c : UInt64) : UInt64 := a + b * 2 + c * 3
@[noinline] def mkAdder (k : UInt64) : UInt64 → UInt64 := fun x => x + k
@[noinline] def apply2 (f : UInt64 → UInt64 → UInt64) (a b : UInt64) : UInt64 := f a b
@[noinline] def pick (b : Bool) : UInt64 → UInt64 → UInt64 → UInt64 := if b then add3 else fun x _ _ => x
partial def foldN (f : UInt64 → UInt64 → UInt64) (n acc : UInt64) : UInt64 :=
  if n == 0 then acc else foldN f (n - 1) (f acc n)
@[noinline] def app1 (f : UInt64 → UInt64 → UInt64) (a : UInt64) : UInt64 → UInt64 := f a
@[noinline] def idf {α : Type} (x : α) : α := x
@[noinline] def appId (f : (UInt64 → UInt64) → UInt64 → UInt64) (g : UInt64 → UInt64) (x : UInt64) : UInt64 := f g x
structure G where g : UInt64 → UInt64
@[noinline] def part1 (f : UInt64 → UInt64 → UInt64) (a : UInt64) : G := ⟨f a⟩
end Clo
open Clo LSC in
def lsc_main (w : UInt64) : UInt64 :=
  let t := rdtsc w
  let z := t - t                            -- runtime zero: defeats constant folding
  let r1 := twice (mkAdder (5 + z)) (10 + z)          -- 20
  let r2 := apply2 (add3 (1 + z)) 2 3                 -- 1+4+9 = 14
  let g := pick (z == 0) (1 + z)                      -- pap of add3 with 1 arg
  let r3 := g 2 3                                     -- 14
  let h := pick (z != 0)                              -- lambda, 3 args
  let r4 := h (7 + z) 8 9                             -- 7
  let r5 := foldN (fun a n => a + n + z) (100 + z) 0  -- 5050
  let r6 := twice (add3 1 (1 + z)) z                  -- 3+3x : 0->3->12
  let r7 := twice (app1 (add3 (1 + z)) (2 + z)) z   -- under-app: add3 1 2 x = 5+3x : 0->5->20
  let r8 := appId idf (mkAdder (4 + z)) (6 + z)      -- over-app: idf g x = g x = 10
  let r9 := (part1 (add3 (2 + z)) (3 + z)).g 4          -- under-app then exact: 2+6+12 = 20
  let r10 := (part1 (fun a b => a * 10 + b) (7 + z)).g 1 -- 71
  let ok := r9 == 20 && r10 == 71 && r7 == 20 && r8 == 10 && r1 == 20 && r2 == 14 && r3 == 14 && r4 == 7 && r5 == 5050 && r6 == 12
  let w := writeStr 1 (if ok then "closures ok\n" else "closures FAIL\n") t
  after w (if ok then 42 else r1 + 100)
