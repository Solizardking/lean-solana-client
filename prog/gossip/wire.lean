-- prog/gossip/wire.lean -- Solana gossip wire format: bincode codec for the
-- Protocol enum + CrdsValue/CrdsData, signature verification, node table.
--
-- Layout facts (from Agave source, v2.0.14 serde and current wincode agree
-- on every field used here):
--   * enums serialize as u32 LE variant tags; Vec lengths are u64 LE
--     (bincode fixint), EXCEPT short_vec fields (tx + ContactInfo vecs)
--     which are LEB128, and serde_varint fields (ContactInfo wallclock,
--     SocketEntry offset) which are LEB128 too.
--   * CrdsValue = signature(64) ‖ CrdsData; the signature signs exactly the
--     serialized CrdsData bytes, verified against the `from` pubkey that
--     starts every CrdsData payload struct.
--   * Protocol: 0 PullRequest(CrdsFilter, CrdsValue), 1 PullResponse,
--     2 PushMessage, 3 PruneMessage, 4 PingMessage(Ping), 5 PongMessage(Pong).
--   * Ping { from, token: [u8;32], signature } signs the 32 token bytes.
--     Pong { from, hash, signature } where hash = SHA-256("SOLANA_PING_PONG"
--     ‖ token) and the signature signs the 32 hash bytes.
--   * CrdsFilter { filter: Bloom { keys: Vec<u64>, bits: BitVec<u64>,
--     num_bits_set: u64 }, mask: u64, mask_bits: u32 }. bv's BitVec
--     serializes as Option<Box<[u64]>> (u8 tag, then u64 word count + words
--     when Some) followed by its bit length u64 -- the v1 encoder omitted the
--     tag and the bit length, so every PullRequest it sent failed to
--     deserialize on Agave/Firedancer (wincode bv.rs; Firedancer
--     deser_bitvec_u64). We send 8 random keys and a zeroed 1408-bit vector:
--     contains() = false for every hash, i.e. "send me everything" for the
--     mask partition.
--   * Agave >= v4.x (mainnet runs v4.4.2) rejects filters with mask_bits <
--     MIN_PULL_REQUEST_MASK_BITS (= 6) at sanitize time, so the client sends
--     mask_bits = 6 and rotates the 64 partitions:
--     mask = (idx << 58) | (!0 >> 6), idx = 0..63.
--   * Agave drops a PullRequest whose caller ContactInfo shred_version !=
--     the cluster's (check_pull_request_shred_version) before any
--     verify_gossip_addr Ping, so the advertised ContactInfo must carry the
--     cluster shred version (mainnet-beta 50093, devnet 7016 as reported by
--     the entrypoints' ip_echo on 2026-12-05; override with shred=N).
--
-- State block (1024-byte ByteArray, all u64 cells unless noted):
--   0 curPos   8 curEnd   16 curErr   24 nodes   32 records   40 verified
--   48 bad     56 malformed   64 packets   72 pongs   80 pulls
--   88 curVariant   96 curPk (32 bytes)   128 curGossipIp   136 curGossipPort
--   144 addrIps (8 x 16 bytes)   272 addrCount   280 addrV6Mask
--   288 dataStart   296 lastSrcIp   304 lastSrcPort   312 advertised IP (nonzero selects shared UDP)
--   328 pullResponses   336 lastVerifiedNs (monotonic ns of the most recent
--   signature-verified record; 0 = none yet)

namespace Wire

-- ── state accessors ────────────────────────────────────────────────────────

def getC (st off w : UInt64) : UInt64 := load64 (st + off) w
def setC (st off v w : UInt64) : UInt64 := store64 (st + off) v w
def incC (st off w : UInt64) : UInt64 :=
  let v := load64 (st + off) w
  store64 (st + off) (v + 1) v

def pos (st w : UInt64) : UInt64 := load64 st w
def setPos (st v w : UInt64) : UInt64 := store64 st v w
def err (st w : UInt64) : UInt64 := load64 (st + 16) w
def setErr (st w : UInt64) : UInt64 := store64 (st + 16) 1 w

/-- begin parsing a packet of `len` bytes. -/
def beginPkt (st len w : UInt64) : UInt64 :=
  let w := store64 st 0 w
  let w := store64 (st + 8) len w
  store64 (st + 16) 0 w

-- ── reader primitives (cursor in state; packet bytes at buf) ───────────────

def rdU8 (st buf w : UInt64) : UInt64 :=
  let p := load64 st w
  let e := load64 (st + 8) p
  if p >= e then
    let w1 := store64 (st + 16) 1 e
    after w1 0
  else
    let b := load8 (buf + p) e
    let w1 := store64 st (p + 1) b
    after w1 b

def rdU32 (st buf w : UInt64) : UInt64 :=
  let b0 := rdU8 st buf w
  let b1 := rdU8 st buf b0
  let b2 := rdU8 st buf b1
  let b3 := rdU8 st buf b2
  after b3 (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

def rdU64 (st buf w : UInt64) : UInt64 :=
  let p := load64 st w
  let e := load64 (st + 8) p
  if p + 8 > e then
    let w1 := store64 (st + 16) 1 e
    after w1 0
  else
    let v := load64 (buf + p) e
    let w1 := store64 st (p + 8) v
    after w1 v

/-- skip n bytes; sets err on overrun. Returns the new token. -/
def rdSkip (st n w : UInt64) : UInt64 :=
  let p := load64 st w
  let e := load64 (st + 8) p
  if n > e - p then store64 (st + 16) 1 e
  else store64 st (p + n) e

/-- LEB128 unsigned varint (serde_varint and short_vec share this shape). -/
partial def rdVarintGo (st buf acc shift w : UInt64) : UInt64 :=
  let b := rdU8 st buf w
  let acc := acc ||| ((b &&& 127) <<< shift)
  if b >= 128 && shift < 63 then rdVarintGo st buf acc (shift + 7) b
  else after b acc

def rdVarint (st buf w : UInt64) : UInt64 := rdVarintGo st buf 0 0 w

/-- copy n bytes from the cursor to dst, advancing the cursor. -/
def rdCopy (st buf dst n w : UInt64) : UInt64 :=
  let p := load64 st w
  let e := load64 (st + 8) p
  if n > e - p then store64 (st + 16) 1 e
  else
    let w1 := Net.copyBytes dst (buf + p) n e
    store64 st (p + n) w1

/-- read a bincode u64 vec length, sanity-capped (a length that cannot fit
    the packet is a parse failure, not a loop). -/
def rdLen (st buf cap w : UInt64) : UInt64 :=
  let n := rdU64 st buf w
  if n > cap then
    let w1 := store64 (st + 16) 1 n
    after w1 0
  else after n n

-- ── writer primitives (buffer at buf, absolute pos in/out) ─────────────────

def wrU8 (buf p v w : UInt64) : UInt64 :=
  let w1 := store8 (buf + p) v w
  after w1 (p + 1)

def wrU16 (buf p v w : UInt64) : UInt64 :=
  let w1 := store16 (buf + p) v w
  after w1 (p + 2)

def wrU32 (buf p v w : UInt64) : UInt64 :=
  let w1 := store32 (buf + p) v w
  after w1 (p + 4)

def wrU64 (buf p v w : UInt64) : UInt64 :=
  let w1 := store64 (buf + p) v w
  after w1 (p + 8)

def wrBytes (buf p src n w : UInt64) : UInt64 :=
  let w1 := Net.copyBytes (buf + p) src n w
  after w1 (p + n)

def wrZeros (buf p n w : UInt64) : UInt64 :=
  let w1 := Net.zeroBytes (buf + p) n w
  after w1 (p + n)

partial def wrVarint (buf p v w : UInt64) : UInt64 :=
  if v < 128 then wrU8 buf p v w
  else
    let p1 := wrU8 buf p ((v &&& 127) ||| 128) w
    wrVarint buf p1 (v >>> 7) p1

-- ── CrdsData sizers ────────────────────────────────────────────────────────
-- Each sizer starts with the cursor on the payload (just past the variant
-- tag, and past the index byte for indexed variants -- the caller handles
-- the index byte) and leaves the cursor just past the payload. Failures set
-- the err flag via the reader primitives or explicit checks. Every sizer
-- first copies the 32-byte `from` pubkey to state+96.

/-- one SocketAddr (std serde): u32 variant; V4: 4B ip + u16 port;
    V6: 16B ip + u16 port + u32 flowinfo + u32 scope_id.
    If `first` != 0 and it is V4, record ip/port as the gossip address. -/
def szSockAddr (st buf first w : UInt64) : UInt64 :=
  let v := rdU32 st buf w
  if v == 0 then
    let p := pos st v            -- cursor now on the 4 ip bytes
    let w := if first != 0 then
        let a := load8 (buf + p) p
        let b := load8 (buf + p + 1) a
        let c := load8 (buf + p + 2) b
        let d := load8 (buf + p + 3) c
        let w1 := setC st 128 ((a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d) d
        let hi := load8 (buf + p + 4) w1
        let lo := load8 (buf + p + 5) hi
        setC st 136 ((hi <<< 8) ||| lo) lo
      else v
    rdSkip st 6 w
  else if v == 1 then rdSkip st 26 v
  else setErr st v

partial def szSockAddrs (st buf i w : UInt64) : UInt64 :=
  if i == 0 then w
  else
    let w1 := szSockAddr st buf (if i == 10 then 1 else 0) w
    let e := err st w1
    if e != 0 then e
    else szSockAddrs st buf (i - 1) w1

/-- variant 0: LegacyContactInfo { id, 10 SocketAddrs, wallclock u64, shred u16 } -/
def szLegacyContactInfo (st buf w : UInt64) : UInt64 :=
  let w := rdCopy st buf (st + 96) 32 w
  let w := szSockAddrs st buf 10 w
  let w := rdSkip st 8 w      -- wallclock
  rdSkip st 2 w               -- shred_version

/-- legacy transaction sizing (for Vote): short_vec lengths throughout. -/
partial def szTxInstrs (st buf i w : UInt64) : UInt64 :=
  if i == 0 then w
  else
    let w := rdSkip st 1 w                       -- program_id_index
    let na := rdVarint st buf w                  -- accounts (short_vec)
    let w := if na > 4096 then setErr st na else rdSkip st na na
    let nd := rdVarint st buf w                  -- data (short_vec)
    let w := if nd > 65536 then setErr st nd else rdSkip st nd nd
    let e := err st w
    if e != 0 then e
    else szTxInstrs st buf (i - 1) w

def szTx (st buf w : UInt64) : UInt64 :=
  let nsig := rdVarint st buf w
  let w := if nsig > 1024 then setErr st nsig else rdSkip st (64 * nsig) nsig
  let w := rdSkip st 3 w                          -- message header
  let nkeys := rdVarint st buf w
  let w := if nkeys > 1024 then setErr st nkeys else rdSkip st (32 * nkeys) nkeys
  let w := rdSkip st 32 w                         -- recent blockhash
  let nix := rdVarint st buf w
  let w := if nix > 1024 then setErr st nix else w
  if nix > 1024 then w else szTxInstrs st buf nix w

/-- variant 1: Vote(VoteIndex u8, Vote { from, transaction, wallclock }) -/
def szVote (st buf w : UInt64) : UInt64 :=
  let w := rdSkip st 1 w                          -- VoteIndex
  let w := rdCopy st buf (st + 96) 32 w
  let w := szTx st buf w
  rdSkip st 8 w                                   -- wallclock

/-- variant 2: LowestSlot(u8, { from, root, lowest, BTreeSet slots,
    Vec stash (must be empty: nonempty stash fails sanitize upstream, and
    EpochIncompleteSlots sizing is not implemented -> fail closed), wallclock }) -/
def szLowestSlot (st buf w : UInt64) : UInt64 :=
  let w := rdSkip st 1 w                          -- deprecated index
  let w := rdCopy st buf (st + 96) 32 w
  let w := rdSkip st 16 w                         -- root + lowest
  let n := rdLen st buf 4096 w                    -- BTreeSet<Slot>: u64 len + 8n
  let w := rdSkip st (8 * n) n
  let m := rdU64 st buf w                         -- stash len
  let w := if m != 0 then setErr st m else w
  rdSkip st 8 w                                   -- wallclock

/-- variants 3,4: AccountsHashes / LegacySnapshotHashes
    { from, Vec<(Slot, Hash)>, wallclock } -/
def szAccountsHashes (st buf w : UInt64) : UInt64 :=
  let w := rdCopy st buf (st + 96) 32 w
  let n := rdLen st buf 4096 w
  let w := rdSkip st (40 * n) n
  rdSkip st 8 w

/-- one CompressedSlots entry for EpochSlots. -/
def szCompressed (st buf w : UInt64) : UInt64 :=
  let v := rdU32 st buf w
  if v == 0 then                                  -- Flate2 { first u64, num u64, Vec<u8> }
    let w := rdSkip st 16 v
    let n := rdLen st buf 1048576 w
    rdSkip st n n
  else if v == 1 then                             -- Uncompressed { first u64, num u64, BitVec<u8> }
    let w := rdSkip st 16 v
    let bits := rdU64 st buf w                    -- BitVec bit length
    let blocks := rdU64 st buf bits               -- block count (u8 blocks)
    let w := if blocks > 1048576 then setErr st blocks else blocks
    rdSkip st blocks w
  else setErr st v

partial def szCompressedVec (st buf i w : UInt64) : UInt64 :=
  if i == 0 then w
  else
    let w1 := szCompressed st buf w
    let e := err st w1
    if e != 0 then e
    else szCompressedVec st buf (i - 1) w1

/-- variant 5: EpochSlots(EpochSlotsIndex u8, { from, Vec<CompressedSlots>, wallclock }) -/
def szEpochSlots (st buf w : UInt64) : UInt64 :=
  let w := rdSkip st 1 w
  let w := rdCopy st buf (st + 96) 32 w
  let n := rdLen st buf 1024 w
  let w := szCompressedVec st buf n n
  rdSkip st 8 w

/-- shared tail of LegacyVersion (6) / Version (7): version struct after
    from + wallclock: 3 x u16, Option<u32> commit, [u32 feature_set if v7]. -/
def szVersionTail (st buf feat w : UInt64) : UInt64 :=
  let w := rdSkip st 6 w                          -- major/minor/patch
  let o := rdU8 st buf w                          -- Option tag
  let w := if o == 1 then rdSkip st 4 o else if o == 0 then o else setErr st o
  if feat != 0 then rdSkip st 4 w else w

def szLegacyVersion (st buf w : UInt64) : UInt64 :=
  let w := rdCopy st buf (st + 96) 32 w
  let w := rdSkip st 8 w                          -- wallclock
  szVersionTail st buf 0 w

def szVersion (st buf w : UInt64) : UInt64 :=
  let w := rdCopy st buf (st + 96) 32 w
  let w := rdSkip st 8 w
  szVersionTail st buf 1 w

/-- variant 8: NodeInstance { from, wallclock, timestamp, token } -/
def szNodeInstance (st buf w : UInt64) : UInt64 :=
  let w := rdCopy st buf (st + 96) 32 w
  rdSkip st 24 w

/-- variant 10: SnapshotHashes { from, full (Slot, Hash), Vec<(Slot, Hash)>, wallclock } -/
def szSnapshotHashes (st buf w : UInt64) : UInt64 :=
  let w := rdCopy st buf (st + 96) 32 w
  let w := rdSkip st 40 w                         -- full
  let n := rdLen st buf 4096 w
  let w := rdSkip st (40 * n) n
  rdSkip st 8 w

/-- variant 11: ContactInfo. pubkey, wallclock varint, outset u64, shred u16,
    version (serde_varint major, minor, patch; u32 commit; u32 feature_set;
    serde_varint client), addrs short_vec of IpAddr,
    sockets short_vec of { key u8, index u8, offset varint },
    extensions short_vec (empty enum: any entry is unsizable -> fail).
    Extracts the gossip socket (key 0) into state+128/136. -/
partial def szCIAddrs (st buf i w : UInt64) : UInt64 :=
  if i == 0 then w
  else
    let idx := getC st 272 w                      -- addrCount so far
    let v := rdU32 st buf idx
    let w := if v == 0 then
        rdCopy st buf (st + 144 + idx * 16) 4 v
      else if v == 1 then
        let w1 := rdCopy st buf (st + 144 + idx * 16) 16 v
        let m := getC st 280 w1
        setC st 280 (m ||| (1 <<< idx)) m
      else setErr st v
    let w := setC st 272 (idx + 1) w
    let e := err st w
    if e != 0 then e
    else szCIAddrs st buf (i - 1) w

partial def szCISockets (st buf i portAcc w : UInt64) : UInt64 :=
  if i == 0 then w
  else
    let key := rdU8 st buf w
    let idx := rdU8 st buf key
    let off := rdVarint st buf idx
    let portAcc := portAcc + off
    let w := if key == 0 then
        let w1 := setC st 136 portAcc off
        let cnt := getC st 272 w1
        if idx < cnt then
          let v6 := getC st 280 cnt
          if ((v6 >>> idx) &&& 1) == 0 then
            let a := load8 (st + 144 + idx * 16) v6
            let b := load8 (st + 144 + idx * 16 + 1) a
            let c := load8 (st + 144 + idx * 16 + 2) b
            let d := load8 (st + 144 + idx * 16 + 3) c
            setC st 128 ((a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d) d
          else w1
        else w1
      else off
    let e := err st w
    if e != 0 then e
    else szCISockets st buf (i - 1) portAcc w

def szContactInfo (st buf w : UInt64) : UInt64 :=
  let w := rdCopy st buf (st + 96) 32 w           -- pubkey
  let w := setC st 128 0 w                        -- clear gossip ip/port
  let w := setC st 136 0 w
  let w := setC st 272 0 w                        -- addrCount = 0
  let w := setC st 280 0 w                        -- v6 mask = 0
  let wc := rdVarint st buf w                     -- wallclock (varint)
  let w := rdSkip st 8 wc                         -- outset
  let w := rdSkip st 2 w                          -- shred_version
  let w := rdVarint st buf w                      -- version.major (serde_varint)
  let w := rdVarint st buf w                      -- version.minor (packed, serde_varint)
  let w := rdVarint st buf w                      -- version.patch (serde_varint)
  let w := rdSkip st 8 w                          -- commit u32, feature_set u32
  let w := rdVarint st buf w                      -- version.client (serde_varint)
  let na := rdVarint st buf w                     -- addrs (short_vec)
  let w := if na > 8 then setErr st na else szCIAddrs st buf na na
  let ns := rdVarint st buf w                     -- sockets (short_vec)
  let w := if ns > 128 then setErr st ns else szCISockets st buf ns 0 ns
  let ne := rdVarint st buf w                     -- extensions (short_vec)
  if ne != 0 then setErr st ne else ne

/-- CrdsData dispatcher: cursor on the variant tag. Returns token;
    success iff err flag stays 0. Variants not implemented (Vote is
    implemented; DuplicateShred 9, Restart* 12/13 are not) fail closed. -/
def sizeData (st buf w : UInt64) : UInt64 :=
  let tag := rdU32 st buf w
  let w := setC st 88 tag tag
  if tag == 0 then szLegacyContactInfo st buf w
  else if tag == 1 then szVote st buf w
  else if tag == 2 then szLowestSlot st buf w
  else if tag == 3 then szAccountsHashes st buf w
  else if tag == 4 then szAccountsHashes st buf w
  else if tag == 5 then szEpochSlots st buf w
  else if tag == 6 then szLegacyVersion st buf w
  else if tag == 7 then szVersion st buf w
  else if tag == 8 then szNodeInstance st buf w
  else if tag == 10 then szSnapshotHashes st buf w
  else if tag == 11 then szContactInfo st buf w
  else setErr st w

-- ── node table (separate buffer: 8192 entries x 40 bytes) ──────────────────
-- entry: pubkey 32B at +0, gossip ip u32 at +32, gossip port u16 at +36.

partial def cmpBytes (a b n w : UInt64) : UInt64 :=
  if n == 0 then after w 1
  else
    let x := load8 a w
    let y := load8 b x
    if x == y then cmpBytes (a + 1) (b + 1) (n - 1) y
    else after y 0

partial def findNode (st nodes i w : UInt64) : UInt64 :=
  let cnt := getC st 24 w
  if i >= cnt then after cnt cnt                -- not found: returns count
  else
    let eq := cmpBytes (nodes + i * 40) (st + 96) 32 cnt
    if eq == 1 then after eq i
    else findNode st nodes (i + 1) eq

/-- insert state+96 pubkey (+ gossip addr at state+128/136) if new. -/
def addNode (st nodes w : UInt64) : UInt64 :=
  let cnt := getC st 24 w
  let idx := findNode st nodes 0 cnt
  if idx < cnt then idx
  else if cnt >= 8192 then idx
  else
    let e := nodes + cnt * 40
    let w := Net.copyBytes e (st + 96) 32 idx
    let ip := getC st 128 w
    let w := store32 (e + 32) ip ip
    let port := getC st 136 w
    let w := store16 (e + 36) port port
    setC st 24 (cnt + 1) w

-- ── value + packet processing ──────────────────────────────────────────────

/-- process one CrdsValue at the cursor. Returns 1 if it was sized and
    verified-or-rejected (packet may continue), 0 if the packet is malformed.
    records/verified/bad counters are updated here. -/
def processValue (st buf vbuf nodes w : UInt64) : UInt64 :=
  let p := pos st w
  let e := getC st 8 p
  if p + 64 > e then
    let w1 := setErr st e
    after w1 0
  else
    let w := setPos st (p + 64) e
    let w := sizeData st buf w
    let er := err st w
    if er != 0 then after er 0
    else
      let dend := pos st er
      let w := incC st 32 dend                       -- records++
      let ok := Ed.verify (st + 96) (buf + p + 64) (dend - (p + 64)) (buf + p) vbuf w
      if ok == 1 then
        let w := incC st 40 ok                       -- verified++
        let nv := PP.nowNs w
        let w := setC st 336 nv nv                   -- lastVerifiedNs = now
        let var := getC st 88 w
        let w := if var == 0 || var == 11 then addNode st nodes var else var
        after w 1
      else
        let w := incC st 48 ok                       -- bad++
        after w 1

partial def processValues (st buf vbuf nodes i w : UInt64) : UInt64 :=
  if i == 0 then w
  else
    let r := processValue st buf vbuf nodes w
    if r == 0 then r
    else processValues st buf vbuf nodes (i - 1) r

/-- answer a PingMessage (cursor is just past the variant tag). The ping's
    own signature is verified first; unverified pings are ignored. -/
def processPing (st buf vbuf sock sendBuf sa seed pk w : UInt64) : UInt64 :=
  let p := pos st w
  let e := getC st 8 p
  if p + 128 > e then setErr st e
  else
    let ok := Ed.verify (buf + p) (buf + p + 32) 32 (buf + p + 64) vbuf e
    if ok != 1 then ok
    else
      let w := GS.put_pingPrefix (sendBuf + 512) ok
      let w := Net.copyBytes (sendBuf + 528) (buf + p + 32) 32 w
      let w := Sha2.sha256Raw (sendBuf + 512) 48 (sendBuf + 560) w
      let w := Ed.sign seed pk (sendBuf + 560) 32 (sendBuf + 592) vbuf w
      let q := wrU32 sendBuf 0 5 w                   -- Protocol::PongMessage
      let q := wrBytes sendBuf q pk 32 q
      let q := wrBytes sendBuf q (sendBuf + 560) 32 q
      let q := wrBytes sendBuf q (sendBuf + 592) 64 q
      let shared := getC st 312 q
      let sent := if shared == 0 then Net.sendConn sock sendBuf 132 shared
        else
          let ip := getC st 296 shared
          let port := getC st 304 ip
          Net.sendTo sock sendBuf 132 sa ip port port
      if Net.failed sent then sent else incC st 72 sent   -- pongs++

/-- process one received packet (len bytes at buf). Sender addr must already
    be in state+296/304. Updates packets/malformed counters. -/
def processPacket (st buf len vbuf nodes sock sendBuf sa seed pk w : UInt64) : UInt64 :=
  let w := beginPkt st len w
  let w := incC st 64 w                              -- packets++
  let tag := rdU32 st buf w
  let w := if tag == 0 then
      let klen := rdLen st buf 65536 tag             -- PullRequest: skip filter
      let w := rdSkip st (8 * klen) klen
      let hb := rdU8 st buf w                        -- BitVec Option tag
      let w := if hb == 1 then
          let blen := rdLen st buf 65536 hb
          rdSkip st (8 * blen) blen
        else if hb == 0 then hb else setErr st hb
      let w := rdSkip st 8 w                         -- BitVec bit length
      let w := rdSkip st 8 w                         -- num_bits_set
      let w := rdSkip st 8 w                         -- mask
      let w := rdSkip st 4 w                         -- mask_bits
      processValue st buf vbuf nodes w
    else if tag == 1 || tag == 2 then                -- PullResponse / PushMessage
      let w := rdSkip st 32 tag                      -- from
      let w := if tag == 1 then incC st 328 w else w   -- pullResponses++
      let n := rdLen st buf 512 w
      processValues st buf vbuf nodes n n
    else if tag == 4 then processPing st buf vbuf sock sendBuf sa seed pk tag
    else if tag == 3 || tag == 5 then tag            -- Prune / Pong: count only
    else setErr st tag
  let e := err st w
  if e != 0 then incC st 56 e else e                 -- malformed++

-- ── encoders ───────────────────────────────────────────────────────────────

/-- ContactInfo CrdsData (variant tag included) at buf+p: single V4 addr,
    single gossip socket entry. Returns end pos. -/
def buildCIData (buf p pk wc outset shred vmaj vmin vpatch vcommit vfeat vclient ip port w : UInt64) : UInt64 :=
  let p := wrU32 buf p 11 w
  let p := wrBytes buf p pk 32 p
  let p := wrVarint buf p wc p
  let p := wrU64 buf p outset p
  let p := wrU16 buf p shred p
  -- solana_version::Version: major/minor/patch/client are serde_varint
  -- (LEB128), commit and feature_set fixed u32. Fixed u16 here shifted every
  -- later field and made Agave drop each pull request (found 2026-12-05).
  let p := wrVarint buf p vmaj p
  let p := wrVarint buf p vmin p
  let p := wrVarint buf p vpatch p
  let p := wrU32 buf p vcommit p
  let p := wrU32 buf p vfeat p
  let p := wrVarint buf p vclient p
  let p := wrVarint buf p 1 p                        -- addrs: 1 entry
  let p := wrU32 buf p 0 p                           -- IpAddr::V4
  let p := wrU8 buf p (ip >>> 24) p
  let p := wrU8 buf p ((ip >>> 16) &&& 255) p
  let p := wrU8 buf p ((ip >>> 8) &&& 255) p
  let p := wrU8 buf p (ip &&& 255) p
  let p := wrVarint buf p 1 p                        -- sockets: 1 entry
  let p := wrU8 buf p 0 p                            -- key 0 = gossip
  let p := wrU8 buf p 0 p                            -- addr index 0
  let p := wrVarint buf p port p                     -- offset (first entry: absolute port)
  wrVarint buf p 0 p                                 -- extensions: 0

/-- full PullRequest message at buf+0, signed with (seed, pk).
    rnd points at >= 64 bytes of randomness for the bloom keys.
    Advertise (myIp, myPort) as our gossip address with the given cluster
    shred version; maskIdx (mod 64) selects the mask_bits = 6 partition.
    Layout: tag 0..4, keys 4..76, BitVec 76..269 (Some 76, words 77,
    bits 85..261, bit length 261), num_bits_set 269, mask 277, mask_bits
    285, signature 289..353, caller CrdsData 353.. Returns total length. -/
def buildPull (buf rnd seed pk vbuf wc outset shred maskIdx myIp myPort w : UInt64) : UInt64 :=
  let p := wrU32 buf 0 0 w                           -- Protocol::PullRequest
  let p := wrU64 buf p 8 p                           -- bloom keys: 8
  let p := wrBytes buf p rnd 64 p
  let p := wrU8 buf p 1 p                            -- BitVec bits: Some
  let p := wrU64 buf p 22 p                          -- 22 u64 words
  let p := wrZeros buf p 176 p
  let p := wrU64 buf p 1408 p                        -- BitVec len = 1408 bits
  let p := wrU64 buf p 0 p                           -- num_bits_set
  let mask := ((maskIdx &&& 63) <<< 58) ||| 0x03FFFFFFFFFFFFFF   -- low 58 bits = !0 >> 6
  let p := wrU64 buf p mask p                        -- partition mask
  let p := wrU32 buf p 6 p                           -- mask_bits = 6 (Agave floor)
  let sigPos := p
  let p := wrZeros buf p 64 p                        -- signature placeholder
  let dataStart := p
  let p := buildCIData buf p pk wc outset shred 2 3 0 0 0 0 myIp myPort p
  let w := Ed.sign seed pk (buf + dataStart) (p - dataStart) (buf + sigPos) vbuf p
  after w p

end Wire
