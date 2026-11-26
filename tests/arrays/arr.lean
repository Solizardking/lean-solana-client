namespace Arr
partial def fill (a : Array UInt64) (i n : UInt64) : Array UInt64 :=
  if i == n then a else fill (a.push (i * i)) (i + 1) n
partial def sumA (a : Array UInt64) (i acc : Nat) : UInt64 :=
  if h : i < a.size then sumA a (i + 1) (acc + (a[i]).toNat) else acc.toUInt64
partial def bfill (b : ByteArray) (i n : Nat) : ByteArray :=
  if i == n then b else bfill (b.push (i % 251).toUInt8) (i + 1) n
partial def bsum (b : ByteArray) (i : Nat) (acc : UInt64) : UInt64 :=
  if h : i < b.size then bsum b (i + 1) (acc + b[i].toUInt64) else acc
end Arr
open Arr LSC in
def lsc_main (w : UInt64) : UInt64 :=
  let t := rdtsc w
  let z := t - t
  let a := fill #[] 0 (1000 + z)                 -- 0^2 .. 999^2
  let s := sumA a 0 0                           -- 332833500
  let a2 := a.set! 3 (7 + z)                    -- persistent update
  let s2 := sumA a2 0 0                          -- s - 9 + 7
  let s1 := sumA a 0 0                           -- old version unchanged
  let b := bfill (ByteArray.emptyWithCapacity 4) 0 (5000 + z.toNat)
  let bs := bsum b 0 0
  let b2 := b.set! 0 (200 + z.toUInt8)
  let p := a.pop
  let a3 := a2.set! 4 (1 + z)
  let c1 := a.push (5 + z)
  let c2 := a.push (6 + z)                     -- branch from the same old version
  let persist := a2[4]! == 16 && a3[4]! == 1 && a[4]! == 16 && a[3]! == 9 && a2[3]! == 7 &&
                 a3[3]! == 7 && c1[1000]! == 5 && c2[1000]! == 6 && c1[1000]! == 5 &&
                 c1.size == 1001 && a.size == 1000 && b[0]! == 0 && b2[0]! == 200 && b[0]! == 0
  let ok := persist && s == 332833500 && s2 == s - 2 && s1 == s && a.size == 1000 && a2.size == 1000 &&
            bs == bsum b 0 0 && b2[0]! == 200 && b[0]! == 0 && b.size == 5000 && p.size == 999 && a[999]! == 998001
  let w := writeStr 1 (if ok then "arrays ok\n" else "arrays FAIL\n") t
  after w (if ok then 42 else 1)
