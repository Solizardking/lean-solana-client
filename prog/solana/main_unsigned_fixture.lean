/-! Four fixed synthetic unsigned messages; no stdin or network. -/
open LSC in
def lsc_main (w : UInt64) : UInt64 :=
  let m := CU.mmap 4096 w
  if m > 0x7FFFFFFFFFFFFFFF then after m 1
  else
    let w := CU.fill m 17 32 m
    let w := CU.fill (m + 32) 34 32 w
    let w := CU.fill (m + 64) 51 32 w
    let out := m + 128
    let w := UnsignedMessage.write m (m + 32) (m + 64) 0 out w
    let w := UnsignedMessage.write m (m + 32) (m + 64) 1 (out + 150) w
    let w := UnsignedMessage.write m (m + 32) (m + 64) 1234567 (out + 300) w
    let w := UnsignedMessage.write m (m + 32) (m + 64) 0xFFFFFFFFFFFFFFFF (out + 450) w
    let n := syscall6 1 1 out 600 0 0 0 w
    after n (if n == 600 then 0 else 1)
