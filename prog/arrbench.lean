namespace AB
partial def bfill (b : ByteArray) (i n : UInt64) : ByteArray :=
  if i == n then b else bfill (b.push (i &&& 255).toUInt8) (i + 1) n
partial def bsum (b : ByteArray) (i n acc : UInt64) : UInt64 :=
  if i == n then acc else bsum b (i + 1) n (acc + (b[i.toNat]!).toUInt64)
partial def bset (b : ByteArray) (i n : UInt64) : ByteArray :=
  if i == n then b else bset (b.set! i.toNat ((i * 7) &&& 255).toUInt8) (i + 1) n
end AB
open AB LSC in
def lsc_main (w : UInt64) : UInt64 :=
  let n : UInt64 := 10000000
  let t0 := rdtsc w
  let b := bfill (ByteArray.emptyWithCapacity 16) 0 (n + (t0 - t0))
  let s := bsum b 0 n 0
  let t1 := rdtsc (after t0 s)
  let b2 := bset b 0 n
  let s2 := bsum b2 0 n 0
  let t2 := rdtsc (after t1 s2)
  let ok := s == 1274991808 && s2 == 1274998848
  let w := writeStr 1 (if ok then "arrbench ok\n" else "arrbench FAIL\n") t2
  after w (if ok then 0 else 1)
