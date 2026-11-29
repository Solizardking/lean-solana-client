/-! `lsc-vote`: the mainnet voting driver binary. Reads one binary record
    on stdin (the Python submission loop, scripts/vote_loop.py, builds it
    from RPC state and pipes the identity seed through stdin only — the
    seed is never in argv, a file, or a log), decides per Tower, and
    prints the signed transaction as hex for the loop to submit.

    Record layout (little-endian u64 fields):
      +0    mode: 0 = build the vote-account create+init tx,
                  1 = decide + build the next vote tx
    Mode 0 (init):
      +8 payer seed (32)   +40 vote seed (32)    +72 vote program (32)
      +104 Rent sysvar (32)  +136 Clock sysvar (32)  +168 blockhash (32)
      +200 lamports u64    +208 commission u64
    Mode 1 (vote):
      +8 voter seed (32)   +40 vote account (32)  +72 vote program (32)
      +104 blockhash (32)  +136 timestamp flag u64  +144 timestamp u64
      +152 candidate slot u64  +160 candidate hash (32)
      +192 fork stake for the depth-8 lockout, +200 for depth 4,
      +208 total stake, +216 other-fork (switch) stake — all scaled
      to units of 1,000,000 lamports by the driver (see tower.lean)
      +224 tower block (528)  +752 fork table (count u64, 48-byte records)

    Output lines: `decision=0` (skip: ignored slot, lockout, threshold
    or switch refusal — the loop must not submit anything), or
    `switch=<0|1>`, `decision=1`, `tx=<hex>`, `tower=<hex of the
    post-vote 528-byte tower block>` for the loop to persist. -/
open LSC PP QC

/-- build the vote (or switch) tx from the post-vote tower S and print it -/
def buildVote (inp work S isSwitch w : UInt64) : UInt64 :=
  let rf := load64 S w
  let root := load64 (S + 8) rf
  let cnt := load64 (S + 16) root
  let tsf := load64 (inp + 136) cnt
  let ts := load64 (inp + 144) tsf
  let tx := work + 4096
  let buf := work + 16384
  let tl := if isSwitch == 1 then
      SolVoteSwitch.voteTxSwitch (inp + 8) (inp + 40) (inp + 72)
        (inp + 104) (S + 32) cnt rf root (inp + 160) tsf ts
        (work + 200000) tx buf ts
    else
      SolVote.voteTx (inp + 8) (inp + 40) (inp + 72) (inp + 104)
        (S + 32) cnt rf root (inp + 160) tsf ts tx buf ts
  let w := pr "switch=" isSwitch tl
  let w := pr "decision=" 1 w
  let w := CU.printHex "tx=" tx tl w
  let w := CU.printHex "tower=" S 528 w
  after w 0

def voteMain (inp work w : UInt64) : UInt64 :=
  let T := work              -- pre-vote tower (pristine copy)
  let S := work + 1024       -- post-vote scratch tower
  let F := inp + 752
  let cand := load64 (inp + 152) w
  let w := SolTower.copyTower (inp + 224) T cand
  let w := SolTower.copyTower (inp + 224) S w
  let rc := SolTower.record S cand w
  if rc == 0 then
    let w := pr "decision=" 0 rc
    after w 0
  else
    let legal := SolTower.checkAll S F cand 0 rc
    if legal == 1 then
      let fs8 := load64 (inp + 192) legal
      let fs4 := load64 (inp + 200) fs8
      let tot := load64 (inp + 208) fs4
      let t8 := SolTower.thresholdOk T S 8 fs8 tot 2 3 tot
      let t4 := SolTower.thresholdOk T S 4 fs4 tot 19 50 t8
      if t8 == 1 && t4 == 1 then buildVote inp work S 0 t4
      else
        let w := pr "decision=" 0 t4
        after w 0
    else
      let ss := load64 (inp + 216) legal
      let tot := load64 (inp + 208) ss
      let sok := SolTower.switchOk T F cand ss tot tot
      if sok == 1 then buildVote inp work S 1 sok
      else
        let w := pr "decision=" 0 sok
        after w 0

def initMain (inp work w : UInt64) : UInt64 :=
  let lam := load64 (inp + 200) w
  let com := load64 (inp + 208) lam
  let txl := SolVoteInit.initTx (inp + 8) (inp + 40) (inp + 72)
    (inp + 104) (inp + 136) (inp + 168) lam com work (work + 4096) com
  let w := pr "decision=" 1 txl
  let w := CU.printHex "tx=" work txl w
  after w 0

def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 1048576 w
  let n := CU.readAll inp 0 inp
  let mode := load64 inp n
  let work := CU.mmap 262144 mode
  if mode == 1 then voteMain inp work mode
  else initMain inp work mode
