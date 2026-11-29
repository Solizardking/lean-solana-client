/-! Tower + fork choice for the Lean Solana client (Phase 5, slice 2).

    Implements the consensus rules specified in PHASE5-VOTING.md, which were
    read from Agave source (solana-vote-program `vote_state/mod.rs`:
    `process_next_vote_slot`, `pop_expired_votes`, `double_lockouts`,
    `process_new_vote_state`; solana-core `consensus.rs`: `Tower`,
    `is_locked_out`, `check_vote_stake_thresholds`,
    `make_check_switch_threshold_decision`). Constants: MAX_LOCKOUT_HISTORY
    = 31, INITIAL_LOCKOUT = 2, VOTE_THRESHOLD_DEPTH = 8,
    VOTE_THRESHOLD_DEPTH_SHALLOW = 4, SWITCH_FORK_THRESHOLD = 0.38,
    VOTE_THRESHOLD_SIZE = 2/3.

    Memory layouts (all integers little-endian u64):

    Tower block T (528 bytes):
      T+0    rootFlag (0 = None, 1 = Some; Agave's Tower root is always Some)
      T+8    root slot
      T+16   lockout count n (0..31)
      T+24   last voted slot
      T+32   lockout records, 16 bytes each, OLDEST first:
             slot u64 at +0, confirmation_count u64 at +8.
             This is exactly the record format `SolVote.wrLocks` consumes,
             so a tower block feeds `SolVote.voteTx` directly.

    Fork table F (caller-sized):
      F+0    record count
      F+8    records, 48 bytes each: slot u64 at +0, parent slot u64 at +8,
             bank hash 32 bytes at +16. Parent slots are always smaller
             than child slots on Solana; the ancestor walk relies on it.

    Stake fractions: `fracGt` / `fracLt` compare a/b against num/den as
    a*den vs b*num in u64. Callers must pass stake amounts pre-scaled
    (the driver uses units of 1,000,000 lamports) so the products stay
    far below 2^64 for any realistic total stake (~6e17 lamports). -/
namespace SolTower
open LSC QC

/-- sentinel: "no such lockout / parent" (never a real slot) -/
def NONE : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- last slot at which a lockout (slot, cc) is still locked out:
    slot + INITIAL_LOCKOUT^cc = slot + 2^cc -/
def lastLockedOut (slot cc : UInt64) : UInt64 := slot + (1 <<< cc)

def recSlot (T i w : UInt64) : UInt64 := load64 (T + 32 + 16 * i) w
def recCc (T i w : UInt64) : UInt64 := load64 (T + 40 + 16 * i) w

/-- pop expired votes from the back: while the newest lockout is NOT
    locked out at `slot` (its last locked-out slot < `slot`), remove it -/
partial def popExpired (T slot w : UInt64) : UInt64 :=
  let n := load64 (T + 16) w
  if n == 0 then w
  else
    let s := recSlot T (n - 1) n
    let cc := recCc T (n - 1) s
    if lastLockedOut s cc < slot then
      let w := store64 (T + 16) (n - 1) cc
      popExpired T slot w
    else cc

/-- move records 1..n-1 down by one (drops the oldest) -/
partial def shiftFront (T i n w : UInt64) : UInt64 :=
  if i + 1 >= n then w
  else
    let s := recSlot T (i + 1) w
    let cc := recCc T (i + 1) s
    let w := store64 (T + 32 + 16 * i) s cc
    let w := store64 (T + 40 + 16 * i) cc w
    shiftFront T (i + 1) n w

/-- Agave `double_lockouts`: for the entry at index i (0 = oldest), if
    stack_depth > i + cc, increment its cc by 1. One pass, at most +1 each -/
partial def doubleLockouts (T i w : UInt64) : UInt64 :=
  let n := load64 (T + 16) w
  if i >= n then w
  else
    let cc := recCc T i n
    if n > i + cc then
      let w := store64 (T + 40 + 16 * i) (cc + 1) cc
      doubleLockouts T (i + 1) w
    else doubleLockouts T (i + 1) cc

/-- push (slot, cc = 1) at index n, set count and last-voted, double
    lockouts; returns `code` (sequenced after all stores) -/
def pushRec (T slot n code w : UInt64) : UInt64 :=
  let w := store64 (T + 32 + 16 * n) slot w
  let w := store64 (T + 40 + 16 * n) 1 w
  let w := store64 (T + 16) (n + 1) w
  let w := store64 (T + 24) slot w
  let w := doubleLockouts T 0 w
  after w code

/-- Agave `process_next_vote_slot`. Returns:
    0 = ignored (slot <= last voted slot, state untouched),
    1 = recorded, 2 = recorded and the root advanced (tower was full,
    the oldest lockout fell off the front and became the new root) -/
partial def record (T slot w : UInt64) : UInt64 :=
  let last := load64 (T + 24) w
  if slot <= last then after last 0
  else
    let w := popExpired T slot last
    let n := load64 (T + 16) w
    if n == 31 then
      let front := recSlot T 0 n
      let w := store64 (T + 0) 1 front
      let w := store64 (T + 8) front w
      let w := shiftFront T 0 31 w
      let w := store64 (T + 16) 30 w
      pushRec T slot 30 2 w
    else pushRec T slot n 1 w

/-- copy a 528-byte tower block from T to D -/
def copyTower (T D w : UInt64) : UInt64 := after w (wcp D T 528)

/-- parent of `slot` in fork table F, or NONE -/
partial def findParent (F slot i w : UInt64) : UInt64 :=
  let cnt := load64 F w
  if i >= cnt then after cnt NONE
  else
    let s := load64 (F + 8 + 48 * i) cnt
    if s == slot then load64 (F + 16 + 48 * i) s
    else findParent F slot (i + 1) s

/-- is `anc` an ancestor of `cur` (or equal)? Walks parent links;
    terminates because parent slots strictly decrease -/
partial def isAnc (F anc cur steps w : UInt64) : UInt64 :=
  if cur == anc then after w 1
  else if cur < anc then after w 0
  else if steps == 0 then after w 0
  else
    let p := findParent F cur 0 w
    if p == NONE then after p 0
    else isAnc F anc p (steps - 1) p

def isAncestor (F anc slot w : UInt64) : UInt64 := isAnc F anc slot 100000 w

/-- after simulating the candidate vote on scratch tower S, every
    remaining lockout slot must be the candidate itself or one of its
    ancestors — Agave's `Tower::is_locked_out`, negated -/
partial def checkAll (S F cand i w : UInt64) : UInt64 :=
  let n := load64 (S + 16) w
  if i >= n then after n 1
  else
    let s := recSlot S i n
    if s == cand then checkAll S F cand (i + 1) s
    else
      let a := isAncestor F s cand s
      if a == 1 then checkAll S F cand (i + 1) a else after a 0

/-- may this tower vote for `cand`? Simulates the recording algorithm on
    scratch block S (clobbered) and applies the lockout check. This is
    the legality gate for a normal (non-switch) vote: candidate must
    descend from every unexpired lockout. Returns 1 = legal, 0 = no -/
def canVote (T S F cand w : UInt64) : UInt64 :=
  let w := copyTower T S w
  let rc := record S cand w
  if rc == 0 then after rc 0
  else checkAll S F cand 0 rc

/-- slot of the lockout `depth` positions back from the newest
    (index n-1-depth), or NONE if the tower is not that deep -/
def nthRecentSlot (T depth w : UInt64) : UInt64 :=
  let n := load64 (T + 16) w
  if n <= depth then after n NONE
  else recSlot T (n - 1 - depth) n

def nthRecentCc (T depth w : UInt64) : UInt64 :=
  let n := load64 (T + 16) w
  if n <= depth then after n 0
  else recCc T (n - 1 - depth) n

/-- does tower T contain the exact record (slot, cc)? (threshold skip rule) -/
partial def containsRec (T slot cc i w : UInt64) : UInt64 :=
  let n := load64 (T + 16) w
  if i >= n then after n 0
  else
    let s := recSlot T i n
    let c := recCc T i s
    if s == slot && c == cc then after c 1
    else containsRec T slot cc (i + 1) c

/-- 1 iff a/b > num/den (stake amounts pre-scaled; see header) -/
def fracGt (a b num den : UInt64) : UInt64 :=
  if a * den > b * num then 1 else 0

/-- 1 iff a/b < num/den (stake amounts pre-scaled; see header) -/
def fracLt (a b num den : UInt64) : UInt64 :=
  if a * den < b * num then 1 else 0

/-- Agave `check_vote_stake_thresholds` for one (depth, num/den) pair,
    evaluated on the POST-vote tower `post` with pre-vote tower `pre`
    for the skip rule: if the tower is not `depth` deep, the check
    passes; if the depth lockout's cc already exceeds `depth` and the
    identical (slot, cc) was present before this vote, the stake check
    is skipped. Otherwise passes iff forkStake/totalStake > num/den,
    where forkStake is the stake that voted for the depth lockout's slot
    or any descendant of it (computed by the driver from cluster data) -/
def thresholdOk (pre post depth forkStake totalStake num den w : UInt64) : UInt64 :=
  let s := nthRecentSlot post depth w
  if s == NONE then after s 1
  else
    let cc := nthRecentCc post depth s
    if cc > depth then
      let had := containsRec pre s cc 0 cc
      if had == 1 then after had 1
      else after had (fracGt forkStake totalStake num den)
    else after cc (fracGt forkStake totalStake num den)

/-- Agave `make_check_switch_threshold_decision`, arithmetic part.
    If `cand` descends from the last voted slot, no switch is needed
    (returns 1; the lockout check still applies separately). Otherwise a
    switch is permitted iff the stake locked out on OTHER forks is
    < 0.38 of total stake; a permitted switch must be submitted as
    UpdateVoteStateSwitch with Hash::default() as the proof hash -/
def switchOk (T F cand switchStake totalStake w : UInt64) : UInt64 :=
  let last := load64 (T + 24) w
  let a := isAncestor F last cand last
  if a == 1 then after a 1
  else after a (fracLt switchStake totalStake 19 50)

end SolTower
