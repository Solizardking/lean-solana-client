-- tests/shred/vectors.lean -- correctness anchors for prog/shred/shred.lean.
-- One signed Merkle FEC set (3 data + 2 code shreds, proof size 3) built by
-- scripts/gen_shred_expected.py from Agave v4.4.2's layout rules; the root
-- there is computed bottom-up (MerkleTree::try_new_with_len), here from each
-- shred's own proof, so the two sides take different paths to it.
--   parse-data    data shreds 0 and 2: every header field, shard index
--   parse-code    code shred 4: coding header, shard index = 3 + 1
--   merkle-root   all 5 shreds yield the generator's root
--   leader-sig    all 5 verify under the leader key; a one-bit-different
--                 key is rejected
--   tamper        one flipped data byte, then one flipped proof byte, fail
--   reject        legacy 0xA5 variant, a short data payload, a code shred
--                 with position >= num_coding_shreds, and LAST_SHRED_IN_SLOT
--                 without DATA_COMPLETE are all rejected by parse
-- Prints one PASS/FAIL line per test; tests/run_shred.sh greps them.

open PP

/-- 1 iff all five shreds (1280-byte stride at base) yield `root`. -/
partial def rootsOk (base inf sc root k acc w : UInt64) : UInt64 :=
  if k == 5 then after w acc
  else
    let p := base + k * 1280
    let len := if k < 3 then 1203 else 1228
    let ok := Shred.parse p len inf w
    let ok2 := if ok == 1 then Shred.merkleRoot p inf sc ok else after ok 0
    let eq := vCmp (sc + 1280) root 32 ok2
    let good := if ok == 1 && ok2 == 1 && eq == 1 then acc else 0
    rootsOk base inf sc root (k + 1) good eq

/-- 1 iff all five shreds verify under pk. -/
partial def sigsOk (base pk inf sc vb k acc w : UInt64) : UInt64 :=
  if k == 5 then after w acc
  else
    let p := base + k * 1280
    let len := if k < 3 then 1203 else 1228
    let ok := Shred.verify p len pk inf sc vb w
    sigsOk base pk inf sc vb (k + 1) (if ok == 1 then acc else 0) ok

def lsc_main (w : UInt64) : UInt64 :=
  let shB := bytesAlloc 8192 w
  let sh := bytesPtr shB w
  let auxB := bytesAlloc 4096 sh
  let aux := bytesPtr auxB sh
  let scB := bytesAlloc 2048 aux
  let sc := bytesPtr scB aux
  let vbB := bytesAlloc 4096 sc
  let vb := bytesPtr vbB sc
  let inf := aux
  let pk := aux + 256
  let root := aux + 288
  let pkBad := aux + 320
  let cp := aux + 1024                        -- 1280-byte copy area
  let w := SX.put_shred0 sh vb
  let w := SX.put_shred1 (sh + 1280) w
  let w := SX.put_shred2 (sh + 2560) w
  let w := SX.put_shred3 (sh + 3840) w
  let w := SX.put_shred4 (sh + 5120) w
  let w := SX.put_leaderPk pk w
  let w := SX.put_root root w

  -- T1: parse-data (shred 0: index 64, 100 body bytes; shred 2: last data
  -- shred, DATA_COMPLETE flag, 174 body bytes)
  let ok0 := Shred.parse sh 1203 inf w
  let k := load64 inf ok0
  let sl := load64 (inf + 8) k
  let ix := load64 (inf + 16) sl
  let ve := load64 (inf + 24) ix
  let fe := load64 (inf + 32) ve
  let ps := load64 (inf + 40) fe
  let rs := load64 (inf + 48) ps
  let sd := load64 (inf + 56) rs
  let pa := load64 (inf + 64) sd
  let fl := load64 (inf + 72) pa
  let sz := load64 (inf + 80) fl
  let a := ok0 == 1 && k == 1 && sl == 1000 && ix == 64 && ve == 50093 && fe == 64
    && ps == 3 && rs == 0 && sd == 0 && pa == 1 && fl == 0 && sz == 188
  let ok2 := Shred.parse (sh + 2560) 1203 inf sz
  let ix := load64 (inf + 16) ok2
  let sd := load64 (inf + 56) ix
  let fl := load64 (inf + 72) sd
  let sz := load64 (inf + 80) fl
  let b := ok2 == 1 && ix == 66 && sd == 2 && fl == 0x40 && sz == 262
  let w := report "parse-data" (if a && b then 1 else 0) sz

  -- T2: parse-code (shred 4: coding position 1 of 2, 3 data shreds)
  let ok4 := Shred.parse (sh + 5120) 1228 inf w
  let k := load64 inf ok4
  let ix := load64 (inf + 16) k
  let ps := load64 (inf + 40) ix
  let nd := load64 (inf + 88) ps
  let nc := load64 (inf + 96) nd
  let pos := load64 (inf + 104) nc
  let sd := load64 (inf + 56) pos
  let po := load64 (inf + 112) sd
  let w := report "parse-code"
    (if ok4 == 1 && k == 2 && ix == 65 && ps == 3 && nd == 3 && nc == 2
        && pos == 1 && sd == 4 && po == 1168 then 1 else 0) po

  -- T3: merkle-root
  let r := rootsOk sh inf sc root 0 1 w
  let w := report "merkle-root" r r

  -- T4: leader-sig (then a key with one bit flipped)
  let s := sigsOk sh pk inf sc vb 0 1 w
  let w := CU.copy pkBad pk 32 s
  let w := CU.flipBit pkBad 3 w
  let bad := Shred.verify sh 1203 pkBad inf sc vb w
  let w := report "leader-sig" (if s == 1 && bad == 0 then 1 else 0) bad

  -- T5: tamper (on a copy: one body byte, then one proof byte)
  let w := CU.copy cp (sh + 1280) 1203 w
  let w := CU.flipBit (cp + 200) 1 w             -- flipBit XORs a mask
  let t1 := Shred.verify cp 1203 pk inf sc vb w
  let w := CU.copy cp (sh + 1280) 1203 t1
  let w := CU.flipBit (cp + 1150) 5 w            -- inside the proof (po 1143)
  let t2 := Shred.verify cp 1203 pk inf sc vb w
  let w := CU.copy cp (sh + 1280) 1203 t2
  let t3 := Shred.verify cp 1203 pk inf sc vb w  -- untouched copy still ok
  let w := report "tamper" (if t1 == 0 && t2 == 0 && t3 == 1 then 1 else 0) t3

  -- T6: reject
  let w := CU.copy cp sh 1203 w
  let w := store8 (cp + 64) 0xA5 w               -- legacy data variant
  let r1 := Shred.parse cp 1203 inf w
  let r2 := Shred.parse sh 1202 inf r1           -- one byte short
  let w := CU.copy cp (sh + 5120) 1228 r2
  let w := store8 (cp + 87) 2 w                  -- position 2 of 2
  let r3 := Shred.parse cp 1228 inf w
  let w := CU.copy cp sh 1203 r3
  let w := store8 (cp + 85) 0x80 w               -- LAST without DATA_COMPLETE
  let r4 := Shred.parse cp 1203 inf w
  let w := report "reject"
    (if r1 == 0 && r2 == 0 && r3 == 0 && r4 == 0 then 1 else 0) r4
  after w 0
