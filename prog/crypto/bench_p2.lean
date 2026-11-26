/-! P2 crypto throughput: AES-128-GCM seal of 1200-byte packets (QUIC-sized) over 64 MiB,
    X25519 scalar multiplications/s, HKDF-Expand-Label (QUIC key derivation)/s. -/
open LSC PP in
partial def sealLoop (ctx iv buf n w : UInt64) : UInt64 :=
  if n == 0 then w else sealLoop ctx iv buf (n - 1) (Aes.gcmSeal ctx iv buf 20 (buf + 20) 1200 (buf + 20) w)

open LSC PP in
partial def xLoop (k u o n w : UInt64) : UInt64 :=
  if n == 0 then w else
    let m := CU.arenaMark w
    let w := X25519.x25519 k u o m
    let w := CU.arenaReset m w
    xLoop k u o (n - 1) w

open LSC PP in
partial def kLoop (s o sc n w : UInt64) : UInt64 :=
  if n == 0 then w else kLoop s o sc (n - 1) (Hk.expandLabel s "quic key" 0 0 o 16 sc w)

open LSC PP in
def lsc_main (w : UInt64) : UInt64 :=
  let m := CU.mmap 1048576 w
  let ctx := m
  let buf := m + 4096
  let w := CU.fill buf 7 4096 m
  let w := Aes.gcmInit ctx buf w
  let n : UInt64 := 55924   -- 55924 * 1200 B ≈ 64 MiB
  let t0 := nowNs w
  let w := sealLoop ctx (buf + 100) buf n t0
  let t1 := nowNs w
  let w := writeStr 1 "aes128gcm_seal_1200B_MBps=" t1
  let w := printU64 (n * 1200 * 1000 / (t1 - t0)) w
  let w := writeStr 1 "\n" w
  let k := m + 8192
  let u := m + 8256
  let o := m + 8320
  let w := CU.fill k 5 64 w
  let xn : UInt64 := 2000
  let t2 := nowNs w
  let w := xLoop k u o xn t2
  let t3 := nowNs w
  let w := writeStr 1 "x25519_ops_per_s=" t3
  let w := printU64 (xn * 1000000000 / (t3 - t2)) w
  let w := writeStr 1 "\n" w
  let sc := m + 65536
  let kn : UInt64 := 20000
  let t4 := nowNs w
  let w := kLoop k o sc kn t4
  let t5 := nowNs w
  let w := writeStr 1 "hkdf_expand_label_per_s=" t5
  let w := printU64 (kn * 1000000000 / (t5 - t4)) w
  after (writeStr 1 "\n" w) 0
