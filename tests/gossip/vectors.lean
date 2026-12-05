-- tests/gossip/vectors.lean -- correctness anchors for the gossip codec.
--   ci-bytes   encoder output == hand-computed ContactInfo bytes (75 B)
--   ci-decode  hand-computed bytes parse cleanly (sizing ok, zero sig -> bad)
--   ci-verify  self-signed ContactInfo verifies; gossip addr extracted
--   pull-layout PullRequest: exact length + spot offsets + self-verify
--   rfc8032    RFC 8032 TEST 1 verifies via Ed.verify; tampered sig rejected
--   pong-hash  SHA-256("SOLANA_PING_PONG" || 0^32) == independent digest
-- Prints one PASS/FAIL line per test; tests/run_gossip.sh greps them.

open PP

def lsc_main (w : UInt64) : UInt64 :=
  let stB := bytesAlloc 1024 w
  let st := bytesPtr stB w
  let pktB := bytesAlloc 4096 st
  let pkt := bytesPtr pktB st
  let sndB := bytesAlloc 2048 pkt
  let snd := bytesPtr sndB pkt
  let nodB := bytesAlloc 327680 snd
  let nod := bytesPtr nodB snd
  let vbB := bytesAlloc 8192 nod
  let vb := bytesPtr vbB nod
  let auxB := bytesAlloc 8192 vb
  let aux := bytesPtr auxB vb
  -- fixed identity: seed = 0x22*32
  let w := CU.fill (aux + 48) 0x22 32 aux
  let w := Ed.publicKey (aux + 48) (aux + 80) w
  let w := CU.fill (aux + 240) 0x11 32 w        -- pkOnes = 0x11*32
  let w := GE.put_ciData (aux + 272) w          -- expected ContactInfo data

  -- T1: ci-bytes
  let e := Wire.buildCIData (aux + 528) 0 (aux + 240) 1 2 0x1234 3 2 300
    0x0A0B0C0D 0x11223344 1 0x01020304 8001 w
  let eq := Wire.cmpBytes (aux + 528) (aux + 272) 75 e
  let w := report "ci-bytes" (if e == 75 && eq == 1 then 1 else 0) eq

  -- T2: ci-decode (expected bytes in a PullResponse, zero signature)
  let w := Net.zeroBytes st 1024 w
  let p := Wire.wrU32 pkt 0 1 w
  let p := Wire.wrZeros pkt p 32 p              -- from
  let p := Wire.wrU64 pkt p 1 p                 -- one value
  let p := Wire.wrZeros pkt p 64 p              -- signature = 0
  let p := Wire.wrBytes pkt p (aux + 272) 75 p
  let w := Wire.processPacket st pkt p vb nod 0 (aux + 4096) (aux + 0) (aux + 48) (aux + 80) p
  let rcd := Wire.getC st 32 w
  let bad := Wire.getC st 48 rcd
  let mal := Wire.getC st 56 bad
  let w := report "ci-decode" (if rcd == 1 && bad == 1 && mal == 0 then 1 else 0) mal

  -- T3: ci-verify (self-signed ContactInfo for our derived pk)
  let w := Net.zeroBytes st 1024 w
  let p := Wire.wrU32 pkt 0 1 w
  let p := Wire.wrBytes pkt p (aux + 80) 32 p
  let p := Wire.wrU64 pkt p 1 p
  let sigPos := p
  let p := Wire.wrZeros pkt p 64 p
  let ds := p
  let p := Wire.buildCIData pkt p (aux + 80) 1 2 0 2 3 0 0 0 0 0x01020304 8001 p
  let w := Ed.sign (aux + 48) (aux + 80) (pkt + ds) (p - ds) (pkt + sigPos) vb p
  let w := Wire.processPacket st pkt p vb nod 0 (aux + 4096) (aux + 0) (aux + 48) (aux + 80) w
  let ver := Wire.getC st 40 w
  let nds := Wire.getC st 24 ver
  let gip := Wire.getC st 128 nds
  let gport := Wire.getC st 136 gip
  let w := report "ci-verify"
    (if ver == 1 && nds == 1 && gip == 0x01020304 && gport == 8001 then 1 else 0) gport

  -- T4: pull-layout (fixed bloom keys 0..7, wallclock 1, port 8001, shred 50093, partition 5)
  let w := store64 (aux + 112) 0 w
  let w := store64 (aux + 120) 1 w
  let w := store64 (aux + 128) 2 w
  let w := store64 (aux + 136) 3 w
  let w := store64 (aux + 144) 4 w
  let w := store64 (aux + 152) 5 w
  let w := store64 (aux + 160) 6 w
  let w := store64 (aux + 168) 7 w
  let len := Wire.buildPull snd (aux + 112) (aux + 48) (aux + 80) vb 1 2 50093 5 0x01020304 8001 w
  -- bytes 0..289 (everything before the signature) must equal the
  -- independently constructed prefix from scripts/gen_gossip_expected.py
  let w := GE.put_pullPrefix (aux + 1552) len
  let pre := Wire.cmpBytes snd (aux + 1552) 289 w
  let s0 := load32 snd pre
  let s1 := load8 (snd + 76) s0                 -- BitVec Option tag
  let s2 := load64 (snd + 261) s1               -- BitVec bit length
  let s3 := load32 (snd + 285) s2               -- mask_bits
  let s4 := load64 (snd + 277) s3               -- mask (partition 5)
  let s5 := load16 (snd + 398) s4               -- caller shred_version
  let s7 := load32 (snd + 353) s5               -- caller CrdsData variant
  let layoutOk := if len == 427 && pre == 1 && s0 == 0 && s1 == 1 && s2 == 1408 && s3 == 6
      && s4 == 0x17FFFFFFFFFFFFFF && s5 == 50093 && s7 == 11 then 1 else 0
  let w := Net.zeroBytes st 1024 s7
  let w := Wire.processPacket st snd len vb nod 0 (aux + 4096) (aux + 0) (aux + 48) (aux + 80) w
  let rcd := Wire.getC st 32 w
  let ver := Wire.getC st 40 rcd
  let bad := Wire.getC st 48 ver
  let mal := Wire.getC st 56 bad
  let ip := Wire.getC st 128 mal
  let port := Wire.getC st 136 ip
  let w := report "pull-layout"
    (if layoutOk == 1 && rcd == 1 && ver == 1 && bad == 0 && mal == 0 && ip == 0x01020304 && port == 8001 then 1 else 0) port

  -- T5: rfc8032 TEST 1 (empty message) through Ed.verify
  let w := GE.put_rfcPk (aux + 528) w
  let w := GE.put_rfcSig (aux + 560) w
  let ok := Ed.verify (aux + 528) (aux + 1552) 0 (aux + 560) vb w
  let b := load8 (aux + 560) ok
  let w := store8 (aux + 560) (b ^^^ 1) b
  let ok2 := Ed.verify (aux + 528) (aux + 1552) 0 (aux + 560) vb w
  let w := report "rfc8032" (if ok == 1 && ok2 == 0 then 1 else 0) ok2

  -- T6: pong-hash for the all-zero token
  let w := GS.put_pingPrefix (aux + 1552) w
  let w := Net.zeroBytes (aux + 1568) 32 w
  let w := Sha2.sha256Raw (aux + 1552) 48 (aux + 1616) w
  let w := GE.put_pongHash0 (aux + 1648) w
  let eq := Wire.cmpBytes (aux + 1616) (aux + 1648) 32 w
  let w := report "pong-hash" eq eq
  after w 0
