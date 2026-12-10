-- Private bridge for scripts/shred_receipt.py. Stdin is
-- [trusted slot (u64 LE)][trusted leader (32 bytes)][raw shred].
-- Bounded to one payload: the final byte detects oversize input.
-- Stdout is one fixed record: [status][kind][slot][index][version]
-- [fec set][proof size][resigned][erasure shard index] (all u64 LE),
-- followed by the 32-byte root (only populated on successful verification).
namespace ShredReceipt

partial def readBounded (p left total w : UInt64) : UInt64 :=
  if left == 0 then after w total
  else
    let n := syscall6 0 0 p left 0 0 0 w
    if n == 0 then after n total
    else if n == 0xFFFFFFFFFFFFFFFC then readBounded p left total n -- EINTR
    else if n > left then after n 0xFFFFFFFFFFFFFFFF
    else readBounded (p + n) (left - n) (total + n) n

/-- Return codes: 0 verified; 1 short; 2 wrong length; 3 unsupported
    variant; 4 parse error; 5 wrong slot; 6 bad proof; 7 bad signature;
    8 oversize; 9 I/O failure. Parsed fields are copied for 0, 5, 6, 7. -/
def check (inp n out inf sc vb w : UInt64) : UInt64 :=
  let p := inp + 40
  if n == 0xFFFFFFFFFFFFFFFF then after w 9
  else if n > 1268 then after w 8
  else if n < 105 then after w 1
  else
    let v := load8 (p + 64) w
    let k := Shred.kindOf v
    if k == 0 then after v 3
    else if n - 40 != Shred.payloadSize k then after v 2
    else
      let ok := Shred.parse p (n - 40) inf v
      if ok == 0 then after ok 4
      else
        let w := CU.copy (out + 8) inf 64 ok
        let slot := load64 (inf + 8) w
        let leaderSlot := load64 inp slot
        if slot != leaderSlot then after leaderSlot 5
        else
          let r := Shred.merkleRoot p inf sc leaderSlot
          if r == 0 then after r 6
          else
            let verified := Ed.verifyStrict (inp + 8) (sc + 1280) 32 p vb r
            if verified == 0 then after verified 7
            else
              let w := CU.copy (out + 72) (sc + 1280) 32 verified
              after w 0

end ShredReceipt

def lsc_main (w : UInt64) : UInt64 :=
  let m := CU.mmap 16384 w
  if m > 0x7FFFFFFFFFFFFFFF then after m 1
  else
    let n := ShredReceipt.readBounded m 1269 0 m
    let out := m + 2048
    let code := ShredReceipt.check m n out (m + 2560) (m + 4096) (m + 8192) n
    let w := store64 out code code
    let written := syscall6 1 1 out 104 0 0 0 w
    after written (if written == 104 then 0 else 1)
