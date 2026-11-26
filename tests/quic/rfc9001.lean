/-! RFC 9001 Appendix A.1-A.3 from stdin (extracted from the RFC text by scripts/rfc9001_vectors.py):
    [dcid 8] then 5 length-prefixed blobs: A.2 CRYPTO frame, A.2 header, A.2 protected packet,
    A.3 payload, A.3 header, A.3 protected packet. -/
open LSC PP in
def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 1048576 w
  let n := CU.readAll inp 0 inp
  let st := CU.mmap 1048576 n
  let sc := st + 65536
  let cks := st
  let sks := st + 2048
  let w := Q.initialKeys inp 8 cks sks sc st
  let w := CU.printHex "client_secret=" (cks + 1040) 32 w
  let w := CU.printHex "client_key=" (cks + 1072) 16 w
  let w := CU.printHex "client_iv=" (cks + 1024) 12 w
  let w := CU.printHex "client_hp=" (cks + 1088) 16 w
  let w := CU.printHex "server_secret=" (sks + 1040) 32 w
  let w := CU.printHex "server_key=" (sks + 1072) 16 w
  let w := CU.printHex "server_iv=" (sks + 1024) 12 w
  let w := CU.printHex "server_hp=" (sks + 1088) 16 w
  let p := inp + 8
  let fl := load64 p w
  let fr := p + 8
  let p := fr + fl
  let hl := load64 p fl
  let hd := p + 8
  let p := hd + hl
  let pl := load64 p hl
  let prot := p + 8
  let p := prot + pl
  let sfl := load64 p pl
  let sfr := p + 8
  let p := sfr + sfl
  let shl := load64 p sfl
  let shd := p + 8
  let p := shd + shl
  let spl := load64 p shl
  let sprot := p + 8
  -- A.2: build and protect the client Initial (pn 2, 4-byte pn, 1162-byte payload)
  let pkt := st + 8192
  let w := CU.zero pkt 2048 spl
  let w := CU.copy pkt hd hl w
  let w := CU.copy (pkt + hl) fr fl w
  let w := Q.protect cks pkt (hl - 4) 4 2 1162 w
  let w := CU.printHex "a2_protected=" pkt (hl + 1162 + 16) w
  -- A.2 receive side: unprotect the RFC's packet with the client keys
  let rx := st + 16384
  let w := CU.copy rx prot pl w
  let r := Q.unprotect cks rx (hl - 4) (rx + pl) 0 w
  let w := writeStr 1 (if r == 0 then "a2_open=FAIL\n" else "a2_open=ok\n") r
  let w := writeStr 1 "a2_pn=" w
  let w := printU64 (r &&& 0xffffffff) w
  let w := writeStr 1 "\n" w
  let w := CU.printHex "a2_payload=" (rx + hl) 1162 w
  -- A.3: protect the server Initial (pn 1, 2-byte pn)
  let pk2 := st + 24576
  let w := CU.copy pk2 shd shl w
  let w := CU.copy (pk2 + shl) sfr sfl w
  let w := Q.protect sks pk2 (shl - 2) 2 1 sfl w
  let w := CU.printHex "a3_protected=" pk2 (shl + sfl + 16) w
  let rx2 := st + 32768
  let w := CU.copy rx2 sprot spl w
  let r2 := Q.unprotect sks rx2 (shl - 2) (rx2 + spl) 0 w
  let w := writeStr 1 (if r2 == 0 then "a3_open=FAIL\n" else "a3_open=ok\n") r2
  let w := CU.printHex "a3_payload=" (rx2 + shl) sfl w
  -- tamper: flip one ciphertext bit in the RFC A.3 packet → must fail
  let w := CU.copy rx2 sprot spl w
  let w := CU.flipBit (rx2 + spl - 20) 1 w
  let r3 := Q.unprotect sks rx2 (shl - 2) (rx2 + spl) 0 w
  after (writeStr 1 (if r3 == 0 then "a3_tamper=rejected\n" else "a3_tamper=ACCEPTED\n") r3) 0
