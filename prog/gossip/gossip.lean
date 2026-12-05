-- prog/gossip/gossip.lean -- lsc gossip client v1.
-- A Solana gossip spy node in pure Lean: ephemeral ed25519 identity, signed
-- PullRequests to a cluster entrypoint, full CrdsValue parsing with every
-- signature verified through the repo's own ed25519, Ping -> Pong replies,
-- and a distinct-node census from ContactInfo records.
--
-- Modes (parsed from /proc/self/cmdline; the lsc runtime has no argv):
--   (default)        live run against devnet, 45 s
--   mainnet          live run against mainnet-beta
--   dur=NN           run duration in seconds (default 45)
--   ip=A.B.C.D       literal entrypoint IP override (skips DNS)
--   advert=A.B.C.D:PORT  bind this UDP port and sign this IPv4 endpoint
--   bind=A.B.C.D     local IPv4 to bind (default 0.0.0.0). On Fly pass the
--                    fly-global-services address so UDP leaves via the
--                    dedicated IPv4 instead of the regional egress NAT.
--   shred=N          cluster shred version signed into our ContactInfo
--                    (default mainnet-beta 50093 / devnet 7016)
--   loopback         self-test: two sockets on 127.0.0.1 exchange a signed
--                    PullRequest, a signed PullResponse and a Ping/Pong.
--
-- aux buffer layout (4096-byte ByteArray):
--   0 sa (16)   16 lenCell   24 pfd (8)   32 tsScratch (16)   48 seed (32)
--   80 pk (32)  112 rnd (128)  240 peerCursor  248 lastPullNs  256 lastStatusNs
--   264 startNs  272 entryIp  280 myPort  288 durationNs  296 cluster (0=devnet,1=mainnet)
--   304 sockFd  320 cmdline (1000)  1344 namebuf (64)  1408 patbuf (64)
--   1472 seedB (32)  1504 pkB (32)  1536 tokenB (32)  1568 posCell   1576 advertised IPv4   1584 requested port
--   1592 shred version   1600 pull partition counter   1608 bind IPv4

open PP

-- ── printing ───────────────────────────────────────────────────────────────

def printIp (ip w : UInt64) : UInt64 :=
  let w := printU64 (ip >>> 24) w
  let w := writeStr 1 "." w
  let w := printU64 ((ip >>> 16) &&& 255) w
  let w := writeStr 1 "." w
  let w := printU64 ((ip >>> 8) &&& 255) w
  let w := writeStr 1 "." w
  printU64 (ip &&& 255) w

def printCounters (st w : UInt64) : UInt64 :=
  let w := writeStr 1 " nodes=" w
  let v := Wire.getC st 24 w
  let w := printU64 v v
  let w := writeStr 1 " records=" w
  let v := Wire.getC st 32 w
  let w := printU64 v v
  let w := writeStr 1 " verified=" w
  let v := Wire.getC st 40 w
  let w := printU64 v v
  let w := writeStr 1 " bad=" w
  let v := Wire.getC st 48 w
  let w := printU64 v v
  let w := writeStr 1 " malformed=" w
  let v := Wire.getC st 56 w
  let w := printU64 v v
  let w := writeStr 1 " pkts=" w
  let v := Wire.getC st 64 w
  let w := printU64 v v
  let w := writeStr 1 " pongs=" w
  let v := Wire.getC st 72 w
  let w := printU64 v v
  let w := writeStr 1 " pulls=" w
  let v := Wire.getC st 80 w
  let w := printU64 v v
  let w := writeStr 1 " pullresp=" w
  let v := Wire.getC st 328 w
  let w := printU64 v v
  let w := writeStr 1 " lastverified_age=" w
  let lv := Wire.getC st 336 w
  let w := if lv == 0 then writeStr 1 "never" lv
    else
      let now := nowNs lv
      let w := printU64 ((now - lv) / 1000000000) now
      writeStr 1 "s" w
  writeStr 1 "\n" w

def printStatus (st aux w : UInt64) : UInt64 :=
  let now := nowNs w
  let start := load64 (aux + 264) now
  let w := writeStr 1 "t=" start
  let w := printU64 ((now - start) / 1000000000) w
  let w := writeStr 1 "s" w
  printCounters st w

-- ── cmdline parsing ────────────────────────────────────────────────────────

def readCmdline (aux w : UInt64) : UInt64 :=
  let w := GS.put_cmdlinePath (aux + 1344) w
  let fd := syscall6 2 (aux + 1344) 0 0 0 0 0 w
  if Net.failed fd then after fd 0
  else
    let n := syscall6 0 fd (aux + 320) 1000 0 0 0 fd
    let c := syscall6 3 fd 0 0 0 0 0 n
    if Net.failed n then after c 0 else after c n

partial def findSubGo (buf len pat plen i w : UInt64) : UInt64 :=
  if i + plen > len then after w 0xFFFFFFFFFFFFFFFF
  else
    let m := Wire.cmpBytes (buf + i) pat plen w
    if m == 1 then after m i else findSubGo buf len pat plen (i + 1) m

/-- offset of pat in buf[0..len), or 0xFFFF...F. -/
def findSub (buf len pat plen w : UInt64) : UInt64 := findSubGo buf len pat plen 0 w

partial def parseOctetGo (buf posCell acc w : UInt64) : UInt64 :=
  let p := load64 posCell w
  let c := load8 (buf + p) p
  if c >= 48 && c <= 57 then
    let w := store64 posCell (p + 1) c
    parseOctetGo buf posCell (acc * 10 + (c - 48)) w
  else after c acc

/-- parse decimal digits at *posCell; advances posCell past the digits. -/
def parseOctet (buf posCell w : UInt64) : UInt64 := parseOctetGo buf posCell 0 w

/-- parse A.B.C.D at *posCell (posCell ends past the last octet). -/
def parseIp (buf posCell w : UInt64) : UInt64 :=
  let a := parseOctet buf posCell w
  let p := load64 posCell a
  let w := store64 posCell (p + 1) p
  let b := parseOctet buf posCell w
  let p := load64 posCell b
  let w := store64 posCell (p + 1) p
  let c := parseOctet buf posCell w
  let p := load64 posCell c
  let w := store64 posCell (p + 1) p
  let d := parseOctet buf posCell w
  after d ((a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d)

/-- Read one bounded decimal field, including its terminator. Return limit+1
    for an empty, overflowing or unterminated field. -/
partial def endpointField (buf len cell limit sep acc digits w : UInt64) : UInt64 :=
  let pos := load64 cell w
  if pos >= len then after pos (limit + 1)
  else
    let c := load8 (buf + pos) pos
    if c == sep && digits != 0 then
      let w := store64 cell (pos + 1) c
      after w acc
    else if c >= 48 && c <= 57 && acc * 10 + c - 48 <= limit then
      let w := store64 cell (pos + 1) c
      endpointField buf len cell limit sep (acc * 10 + c - 48) (digits + 1) w
    else after c (limit + 1)

def configureAdvert (aux len start w : UInt64) : UInt64 :=
  let buf := aux + 320
  let cell := aux + 1568
  let w := store64 cell start w
  let a := endpointField buf len cell 255 46 0 0 w
  let b := endpointField buf len cell 255 46 0 0 a
  let c := endpointField buf len cell 255 46 0 0 b
  let d := endpointField buf len cell 255 58 0 0 c
  let port := endpointField buf len cell 65535 0 0 0 d
  let ip := (a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d
  if a > 255 || b > 255 || c > 255 || d > 255 || ip == 0 || port == 0 || port > 65535 then
    after port 0
  else
    let w := store64 (aux + 1576) ip port
    let w := store64 (aux + 1584) port w
    after w 1

/-- write an ASCII pattern (<= 8 bytes from a u64 constant, LE) at dst. -/
def putPat (dst v n w : UInt64) : UInt64 :=
  let w := store64 dst v w
  after w n

-- pattern constants (LE byte order in the u64):
-- "mainnet"  = 6d 61 69 6e 6e 65 74 -> 0x74656e6e69616d
-- "loopback" = 6c 6f 6f 70 62 61 63 6b -> 0x6b636162706f6f6c
-- "dur="     = 64 75 72 3d -> 0x3d727564
-- "ip="      = 69 70 3d -> 0x3d7069

-- ── pull target selection ──────────────────────────────────────────────────

partial def pickTargetGo (st nod aux tries w : UInt64) : UInt64 :=
  let cnt := Wire.getC st 24 w
  if tries == 0 || cnt == 0 then
    let eip := load64 (aux + 272) cnt
    after eip ((eip <<< 32) ||| 8001)
  else
    let cur := load64 (aux + 240) cnt
    let idx := cur % cnt
    let e := nod + idx * 40
    let ip := load32 (e + 32) cur
    let port := load16 (e + 36) ip
    let w := store64 (aux + 240) (cur + 1) port
    if ip != 0 && port != 0 && ip != 0x7F000001 then after w ((ip <<< 32) ||| port)
    else pickTargetGo st nod aux (tries - 1) w

/-- packed (ip <<< 32) ||| port of the next pull target. -/
def pickTarget (st nod aux w : UInt64) : UInt64 := pickTargetGo st nod aux 16 w

-- ── connected-socket peer pool ─────────────────────────────────────────────
-- aux+2048: 8 entries x 24 bytes { fd, ip, port }; aux+2240: pollfds (8x8);
-- aux+2304: pool count. The sandbox blocks unconnected sendto (EPERM), so
-- every peer gets a connect()ed socket; pong replies go back on the socket
-- the ping arrived on.

partial def poolFind (aux ip port i w : UInt64) : UInt64 :=
  let cnt := load64 (aux + 2304) w
  if i >= cnt then after cnt cnt
  else
    let e := aux + 2048 + i * 24
    let fip := load64 (e + 8) cnt
    let fport := load64 (e + 16) fip
    if fip == ip && fport == port then after fport i
    else poolFind aux ip port (i + 1) fport

/-- connected fd for (ip, port); creates, connects and registers if new.
    Returns the fd, or a value with Net.failed set. -/
def poolConnect (aux ip port w : UInt64) : UInt64 :=
  let idx := poolFind aux ip port 0 w
  let cnt := load64 (aux + 2304) idx
  if idx < cnt then load64 (aux + 2048 + idx * 24) cnt
  else if cnt >= 8 then after cnt 0xFFFFFFFFFFFFFFFF
  else
    let fd := Net.udpSocket cnt
    if Net.failed fd then fd
    else
      let cr := Net.connectTo fd (aux + 0) ip port fd
      if Net.failed cr then cr
      else
        let e := aux + 2048 + cnt * 24
        let w := store64 e fd cr
        let w := store64 (e + 8) ip w
        let w := store64 (e + 16) port w
        let w := store64 (aux + 2304) (cnt + 1) w
        after w fd

def doPull (st snd nod vb aux now w : UInt64) : UInt64 :=
  let w := Net.random (aux + 112) 64 w
  let rt := Net.nowRtNs (aux + 32) w
  let wc := rt / 1000000
  let myPort := load64 (aux + 280) rt
  let advertised := load64 (aux + 1576) myPort
  let shred := load64 (aux + 1592) advertised
  let midx := load64 (aux + 1600) shred
  let w := store64 (aux + 1600) (midx + 1) midx
  let len := Wire.buildPull snd (aux + 112) (aux + 48) (aux + 80) vb wc wc shred midx advertised myPort w
  let tgt := pickTarget st nod aux len
  let ip := tgt >>> 32
  let port := tgt &&& 65535
  let sent := if advertised != 0 then
      let fd := load64 (aux + 304) tgt
      Net.sendTo fd snd len aux ip port fd
    else
      let fd := poolConnect aux ip port tgt
      if Net.failed fd then fd else Net.sendConn fd snd len fd
  let w := if Net.failed sent then sent else Wire.incC st 80 sent
  store64 (aux + 248) now w

-- ── live loop ──────────────────────────────────────────────────────────────

partial def buildPfds (aux i w : UInt64) : UInt64 :=
  let cnt := load64 (aux + 2304) w
  if i >= cnt then cnt
  else
    let fd := load64 (aux + 2048 + i * 24) cnt
    let w := Net.pfdSet (aux + 2240) i fd fd
    buildPfds aux (i + 1) w

/-- Drain each ready socket once. On the shared socket recvfrom supplies
    the sender; connected sockets have a fixed peer in the pool. -/
partial def recvReady (st pkt snd nod vb aux i w : UInt64) : UInt64 :=
  let cnt := load64 (aux + 2304) w
  if i >= cnt then cnt
  else
    let rv := Net.pfdReady (aux + 2240) i cnt
    let w := if rv != 0 then
        let e := aux + 2048 + i * 24
        let fd := load64 e rv
        let shared := load64 (aux + 1576) fd
        let n := if shared != 0 then Net.recvFrom fd pkt 4096 aux (aux + 16) shared
          else Net.recvConn fd pkt 4096 shared
        if Net.failed n then n
        else
          let ip := if shared != 0 then Net.sockIp aux n else load64 (e + 8) n
          let w := Wire.setC st 296 ip ip
          let port0 := if shared != 0 then Net.sockPort aux w else load64 (e + 16) w
          -- Fly's UDP proxy rewrites the source port of datagrams that reach a
          -- service-port socket (observed: Ping from 34.83.231.102:33386, not :8001),
          -- so a Pong to the observed port never reaches Agave's gossip socket and the
          -- ping gate stays closed. The entrypoint's gossip port is 8001 (same port
          -- ip_echo uses), so answer it there.
          let eip := load64 (aux + 272) port0
          let port := if ip == eip then 8001 else port0
          let w := Wire.setC st 304 port port
          Wire.processPacket st pkt n vb nod fd snd (aux + 0) (aux + 48) (aux + 80) w
      else rv
    recvReady st pkt snd nod vb aux (i + 1) w

partial def liveLoop (st pkt snd nod vb aux w : UInt64) : UInt64 :=
  let now := nowNs w
  let start := load64 (aux + 264) now
  let dur := load64 (aux + 288) start
  if now - start >= dur then after dur now
  else
    let lp := load64 (aux + 248) dur
    let w := if now - lp >= 3000000000 then doPull st snd nod vb aux now lp else lp
    let w := buildPfds aux 0 w
    let cnt := load64 (aux + 2304) w
    let pr := Net.pollMany (aux + 2240) cnt 200 w
    let w := if pr != 0 && !Net.failed pr then recvReady st pkt snd nod vb aux 0 pr else pr
    let ls := load64 (aux + 256) w
    let w := if now - ls >= 5000000000 then
        let w1 := printStatus st aux ls
        store64 (aux + 256) now w1
      else ls
    liveLoop st pkt snd nod vb aux w

/-- resolve the entrypoint IP into aux+272 (cmdline ip= wins, then DNS,
    then the fallback constants), printing the source. Returns the IP. -/
def resolveEntrypoint (aux pkt w : UInt64) : UInt64 :=
  let pre := load64 (aux + 272) w
  if pre != 0 then
    let w1 := writeStr 1 "entrypoint source: cmdline ip=\n" pre
    after w1 pre
  else
    let cluster := load64 (aux + 296) pre
    let hlen := if cluster == 1 then GS.len_mainnetHost else GS.len_devnetHost
    let w := if cluster == 1 then GS.put_mainnetHost (aux + 1344) cluster
      else GS.put_devnetHost (aux + 1344) cluster
    let dfd := Net.udpSocket w
    let ip := if Net.failed dfd then after dfd 0
      else Net.dnsResolveA dfd pkt (aux + 0) (aux + 16) (aux + 24)
        0x01010101 (aux + 1344) hlen dfd
    if ip != 0 then
      let w1 := store64 (aux + 272) ip ip
      let w2 := writeStr 1 "entrypoint source: dns (1.1.1.1)\n" w1
      after w2 ip
    else
      let fb := if cluster == 1 then 0x2253E766 else 0x23C53569
      let w1 := store64 (aux + 272) fb ip
      let w2 := writeStr 1 "entrypoint source: fallback constant (dns failed)\n" w1
      after w2 fb

def runLive (st pkt snd nod vb aux w : UInt64) : UInt64 :=
  let w := Net.random (aux + 48) 32 w
  let w := Ed.publicKey (aux + 48) (aux + 80) w
  let w := resolveEntrypoint aux pkt w
  -- Register the bound socket as the first poll entry. In advertised mode
  -- it stays unconnected so other peers can send their reachability Pings.
  let fd := Net.udpSocket w
  if Net.failed fd then
    let w1 := writeStr 1 "FATAL socket() failed\n" fd
    after w1 1
  else
    let port := load64 (aux + 1584) fd
    let bip := load64 (aux + 1608) port
    let br := Net.bindAddr fd aux bip port bip
    if Net.failed br then
      let w1 := writeStr 1 "FATAL bind() failed\n" br
      after w1 1
    else
      let w := Net.sockName fd (aux + 0) (aux + 16) br
      let myPort := Net.sockPort (aux + 0) w
      let w := store64 (aux + 280) myPort myPort
      let w := store64 (aux + 304) fd w
      let eip := load64 (aux + 272) w
      let advertised := load64 (aux + 1576) eip
      let w := Wire.setC st 312 advertised advertised
      let cr := if advertised == 0 then Net.connectTo fd aux eip 8001 w else after w 0
      if Net.failed cr then
        let w1 := writeStr 1 "FATAL connect(entrypoint) failed\n" cr
        after w1 1
      else
        let e := aux + 2048
        let w := store64 e fd cr
        let w := store64 (e + 8) eip w
        let w := store64 (e + 16) 8001 w
        let w := store64 (aux + 2304) 1 w
        let cluster := load64 (aux + 296) w
        let w := writeStr 1 "gossip-client v1 cluster=" cluster
        let w := if cluster == 1 then writeStr 1 "mainnet-beta" w else writeStr 1 "devnet" w
        let w := writeStr 1 " entrypoint=" w
        let eip2 := load64 (aux + 272) w
        let w := printIp eip2 eip2
        let w := writeStr 1 ":8001 bind-port=" w
        let mp := load64 (aux + 280) w
        let w := printU64 mp mp
        let w := writeStr 1 " advertised=" w
        let w := printIp advertised w
        let w := writeStr 1 ":" w
        let w := printU64 mp w
        let w := writeStr 1 " shred-version=" w
        let sv := load64 (aux + 1592) w
        let w := printU64 sv sv
        let w := writeStr 1 " bind=" w
        let bi := load64 (aux + 1608) w
        let w := printIp bi bi
        let w := writeStr 1 "\n" w
        let w := CU.printHex "id=" (aux + 80) 32 w
        let start := nowNs w
        let w := store64 (aux + 264) start start
        let w := store64 (aux + 248) 0 w
        let w := store64 (aux + 256) start w
        let w := liveLoop st pkt snd nod vb aux w
        let w := writeStr 1 "SUMMARY" w
        let w := printCounters st w
        after w 0


-- ── loopback self-test ─────────────────────────────────────────────────────

/-- poll up to 3 s for one packet on the connected fd; if one arrives, record
    the (known) peer as sender in state and process it with identity
    (mySeed, myPk). Pong replies go out on fd itself (aux+1800 send scratch).
    Returns 1 if a packet was processed, else 0. -/
def recvProcess (st pkt nod vb aux fd srcIp srcPort mySeed myPk w : UInt64) : UInt64 :=
  let pr := Net.pollIn fd (aux + 24) 3000 w
  if pr == 0 || Net.failed pr then after pr 0
  else
    let n := Net.recvConn fd pkt 4096 pr
    if Net.failed n then after n 0
    else
      let w := Wire.setC st 296 srcIp n
      let w := Wire.setC st 304 srcPort w
      let w := Wire.processPacket st pkt n vb nod fd (aux + 1800) (aux + 0) mySeed myPk w
      after w 1

/-- receive B's pong on fdB and fully check it: variant 5, from = A's pk,
    hash = SHA-256("SOLANA_PING_PONG" \u2016 tokenB), signature verifies. -/
def checkPong (pkt snd vb aux w : UInt64) : UInt64 :=
  let fdB := load64 (aux + 308) w
  let pr := Net.pollIn fdB (aux + 24) 3000 fdB
  if pr == 0 || Net.failed pr then after pr 0
  else
    let n := Net.recvConn fdB pkt 4096 pr
    if Net.failed n || n != 132 then after n 0
    else
      let tag := load32 pkt n
      let fOk := Wire.cmpBytes (pkt + 4) (aux + 80) 32 tag
      let w := GS.put_pingPrefix (snd + 512) fOk
      let w := Net.copyBytes (snd + 528) (aux + 1536) 32 w
      let w := Sha2.sha256Raw (snd + 512) 48 (snd + 560) w
      let hOk := Wire.cmpBytes (pkt + 36) (snd + 560) 32 w
      let sOk := Ed.verify (aux + 80) (pkt + 36) 32 (pkt + 68) vb hOk
      after sOk (if tag == 5 && fOk == 1 && hOk == 1 && sOk == 1 then 1 else 0)

def runLoopback (st pkt snd nod vb aux w : UInt64) : UInt64 :=
  let w := Net.random (aux + 48) 32 w
  let w := Ed.publicKey (aux + 48) (aux + 80) w
  let w := Net.random (aux + 1472) 32 w
  let w := Ed.publicKey (aux + 1472) (aux + 1504) w
  let fdA := Net.udpSocket w
  let w := store64 (aux + 304) fdA fdA
  let w := Net.bindAddr fdA (aux + 0) 0x7F000001 19711 w
  let w := Net.connectTo fdA (aux + 0) 0x7F000001 19712 w
  let fdB := Net.udpSocket w
  let w := store64 (aux + 308) fdB fdB
  let w := Net.bindAddr fdB (aux + 0) 0x7F000001 19712 w
  let w := Net.connectTo fdB (aux + 0) 0x7F000001 19711 w
  -- A -> B: signed PullRequest (A's caller ContactInfo inside)
  let w := Net.random (aux + 112) 64 w
  let rt := Net.nowRtNs (aux + 32) w
  let wc := rt / 1000000
  let len := Wire.buildPull snd (aux + 112) (aux + 48) (aux + 80) vb wc wc 50093 0 0x7F000001 19711 wc
  let w := Net.sendConn fdA snd len len
  let r1 := recvProcess st pkt nod vb aux fdB 0x7F000001 19711 (aux + 1472) (aux + 1504) w
  -- B -> A: PullResponse carrying B's signed ContactInfo
  let rt := Net.nowRtNs (aux + 32) r1
  let wc := rt / 1000000
  let p := Wire.wrU32 snd 0 1 wc
  let p := Wire.wrBytes snd p (aux + 1504) 32 p
  let p := Wire.wrU64 snd p 1 p
  let sigPos := p
  let p := Wire.wrZeros snd p 64 p
  let ds := p
  let p := Wire.buildCIData snd p (aux + 1504) wc wc 0 2 3 0 0 0 0 0x7F000001 19712 p
  let w := Ed.sign (aux + 1472) (aux + 1504) (snd + ds) (p - ds) (snd + sigPos) vb p
  let w := Net.sendConn fdB snd p w
  let r2 := recvProcess st pkt nod vb aux fdA 0x7F000001 19712 (aux + 48) (aux + 80) w
  -- B -> A: Ping (token at aux+1536); A must answer with a valid Pong
  let w := Net.random (aux + 1536) 32 r2
  let q := Wire.wrU32 snd 0 4 w
  let q := Wire.wrBytes snd q (aux + 1504) 32 q
  let q := Wire.wrBytes snd q (aux + 1536) 32 q
  let w := Ed.sign (aux + 1472) (aux + 1504) (aux + 1536) 32 (snd + 1024) vb q
  let q := Wire.wrBytes snd q (snd + 1024) 64 w
  let w := Net.sendConn fdB snd q q
  let r3 := recvProcess st pkt nod vb aux fdA 0x7F000001 19712 (aux + 48) (aux + 80) w
  let pongOk := checkPong pkt snd vb aux r3
  -- verdict
  let w := writeStr 1 "LOOPBACK" pongOk
  let w := printCounters st w
  let rcd := Wire.getC st 32 w
  let ver := Wire.getC st 40 rcd
  let bad := Wire.getC st 48 ver
  let mal := Wire.getC st 56 bad
  let nds := Wire.getC st 24 mal
  let pr := Wire.getC st 328 nds
  let lv := Wire.getC st 336 pr
  if rcd == 2 && ver == 2 && bad == 0 && mal == 0 && nds == 2 && pongOk == 1
      && pr == 1 && lv != 0 then
    let w := writeStr 1 "LOOPBACK PASS\n" lv
    after w 0
  else
    let w := writeStr 1 "LOOPBACK FAIL\n" lv
    after w 1


-- ── entry point ────────────────────────────────────────────────────────────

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
  let auxB := bytesAlloc 4096 vb
  let aux := bytesPtr auxB vb
  let w := Net.zeroBytes st 1024 aux
  let w := Net.zeroBytes aux 4096 w
  let clen := readCmdline aux w
  let w := putPat (aux + 1408) 0x6b636162706f6f6c 8 clen
  let lb := findSub (aux + 320) clen (aux + 1408) 8 w
  if lb != 0xFFFFFFFFFFFFFFFF then runLoopback st pkt snd nod vb aux lb
  else
    let w := putPat (aux + 1408) 0x74656e6e69616d 7 lb
    let mn := findSub (aux + 320) clen (aux + 1408) 7 w
    let w := store64 (aux + 296) (if mn != 0xFFFFFFFFFFFFFFFF then 1 else 0) mn
    let w := store64 (aux + 288) 45000000000 w
    let w := putPat (aux + 1408) 0x3d727564 4 w
    let dp := findSub (aux + 320) clen (aux + 1408) 4 w
    let w := if dp != 0xFFFFFFFFFFFFFFFF then
        let w1 := store64 (aux + 1568) (dp + 4) dp
        let secs := parseOctet (aux + 320) (aux + 1568) w1
        store64 (aux + 288) (secs * 1000000000) secs
      else dp
    let w := putPat (aux + 1408) 0x3d7069 3 w
    let ip := findSub (aux + 320) clen (aux + 1408) 3 w
    let w := if ip != 0xFFFFFFFFFFFFFFFF then
        let w1 := store64 (aux + 1568) (ip + 3) ip
        let v := parseIp (aux + 320) (aux + 1568) w1
        store64 (aux + 272) v v
      else ip
    let cl := load64 (aux + 296) w
    let w := store64 (aux + 1592) (if cl == 1 then 50093 else 7016) cl
    let w := putPat (aux + 1408) 0x3d6465726873 6 w      -- "shred="
    let sp := findSub (aux + 320) clen (aux + 1408) 6 w
    let w := if sp != 0xFFFFFFFFFFFFFFFF then
        let w1 := store64 (aux + 1568) (sp + 6) sp
        let v := parseOctet (aux + 320) (aux + 1568) w1
        store64 (aux + 1592) (v &&& 65535) v
      else sp
    let w := putPat (aux + 1408) 0x3d646e6962 5 w        -- "bind="
    let bp := findSub (aux + 320) clen (aux + 1408) 5 w
    let w := if bp != 0xFFFFFFFFFFFFFFFF then
        let w1 := store64 (aux + 1568) (bp + 5) bp
        let v := parseIp (aux + 320) (aux + 1568) w1
        store64 (aux + 1608) v v
      else bp
    -- Match a complete argv prefix, including the preceding NUL separator.
    let w := putPat (aux + 1408) 0x3d74726576646100 8 w
    let pos := findSub (aux + 320) clen (aux + 1408) 8 w
    let ok := if pos == 0xFFFFFFFFFFFFFFFF then after pos 1
      else configureAdvert aux clen (pos + 8) pos
    if ok == 0 then
      let w := writeStr 1 "Invalid advert endpoint; expected IPv4:port\n" ok
      after w 1
    else runLive st pkt snd nod vb aux ok
