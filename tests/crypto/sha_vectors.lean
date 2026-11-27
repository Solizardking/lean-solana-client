open LSC Sha2 CU in
def lsc_main (w : UInt64) : UInt64 :=
  let out := globals w + 32768
  let s0 := ""
  let s1 := "abc"
  let s2 := "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
  let s3 := "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
  let w := sha256Raw (strData s0) (strLen s0) out w
  let w := printHex "sha256 empty " out 32 w
  let w := sha256Raw (strData s1) (strLen s1) out w
  let w := printHex "sha256 abc " out 32 w
  let w := sha256Raw (strData s2) (strLen s2) out w
  let w := printHex "sha256 448 " out 32 w
  let w := sha256Raw (strData s3) (strLen s3) out w
  let w := printHex "sha256 896 " out 32 w
  let w := sha512Raw (strData s0) (strLen s0) out w
  let w := printHex "sha512 empty " out 64 w
  let w := sha512Raw (strData s1) (strLen s1) out w
  let w := printHex "sha512 abc " out 64 w
  let w := sha512Raw (strData s2) (strLen s2) out w
  let w := printHex "sha512 448 " out 64 w
  let w := sha512Raw (strData s3) (strLen s3) out w
  let w := printHex "sha512 896 " out 64 w
  -- 1,000,000 x 'a' in a fresh ByteArray (exercises the ByteArray wrappers too)
  let big := bytesAlloc 1000000 w
  let p := bytesPtr big w
  let w := fill p 97 1000000 p
  let d := sha256 (afterBytes w big) w
  let q := bytesPtr d w
  let w := printHex "sha256 million_a " q 32 q
  let d2 := sha512 (afterBytes w big) w
  let q2 := bytesPtr d2 w
  let w := printHex "sha512 million_a " q2 64 q2
  -- forced paths: scalar (mode 1) and SHA-NI (mode 2) must produce identical digests
  let w := sha256RawMode 1 (strData s1) (strLen s1) out w
  let w := printHex "sha256s abc " out 32 w
  let w := sha256RawMode 2 (strData s1) (strLen s1) out w
  let w := printHex "sha256n abc " out 32 w
  let w := sha256RawMode 1 (strData s3) (strLen s3) out w
  let w := printHex "sha256s 896 " out 32 w
  let w := sha256RawMode 2 (strData s3) (strLen s3) out w
  let w := printHex "sha256n 896 " out 32 w
  let p := bytesPtr big w
  let w := sha256RawMode 1 p 1000000 out w
  let w := printHex "sha256s million_a " out 32 w
  let w := sha256RawMode 2 p 1000000 out w
  let w := printHex "sha256n million_a " out 32 w
  after w 0
