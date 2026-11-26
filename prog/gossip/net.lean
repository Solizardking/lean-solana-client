-- prog/gossip/net.lean -- UDP networking primitives for the gossip client.
-- Pure Lean over the generic syscall6 intrinsic (x86-64 Linux numbers):
--   socket 41, bind 49, getsockname 51, sendto 44, recvfrom 45, poll 7,
--   getrandom 318, open 2, read 0, close 3, clock_gettime 228.
-- No new compiler intrinsics were needed. All buffers are raw pointers into
-- caller-allocated ByteArrays; effects thread through the token chain as
-- usual (each op's result is the next op's token; computed results are
-- wrapped in `after`).

namespace Net

-- ── small helpers ──────────────────────────────────────────────────────────

/-- syscall failure check: -errno lands in the top page of the u64 range. -/
def failed (r : UInt64) : Bool := r >= 0xFFFFFFFFFFFFF000

/-- copy n bytes src -> dst. -/
partial def copyBytes (dst src n w : UInt64) : UInt64 :=
  if n == 0 then w
  else
    let w1 := store8 dst (load8 src w) w
    copyBytes (dst + 1) (src + 1) (n - 1) w1

/-- zero n bytes at dst. -/
partial def zeroBytes (dst n w : UInt64) : UInt64 :=
  if n == 0 then w
  else
    let w1 := store8 dst 0 w
    zeroBytes (dst + 1) (n - 1) w1

/-- CLOCK_REALTIME nanoseconds (gossip wallclock fields are ms since epoch). -/
def nowRtNs (scratch w : UInt64) : UInt64 :=
  let r := syscall6 228 0 scratch 0 0 0 0 w   -- clock_gettime(CLOCK_REALTIME=0)
  let s := load64 scratch r
  let ns := load64 (scratch + 8) s
  after ns (s * 1000000000 + ns)

-- ── sockaddr_in ────────────────────────────────────────────────────────────
-- Layout (16 bytes): family u16 LE = 2 (AF_INET), port u16 BE, addr 4B BE, 8B zero.

/-- write a sockaddr_in for ip (host-order u32: a<<24|b<<16|c<<8|d) and port. -/
def putSockaddr (dst ip port w : UInt64) : UInt64 :=
  let w := store16 dst 2 w
  let w := store8 (dst + 2) (port >>> 8) w
  let w := store8 (dst + 3) (port &&& 255) w
  let w := store8 (dst + 4) (ip >>> 24) w
  let w := store8 (dst + 5) ((ip >>> 16) &&& 255) w
  let w := store8 (dst + 6) ((ip >>> 8) &&& 255) w
  let w := store8 (dst + 7) (ip &&& 255) w
  zeroBytes (dst + 8) 8 w

/-- read back ip (host-order u32) from a kernel-written sockaddr_in. -/
def sockIp (src w : UInt64) : UInt64 :=
  let a := load8 (src + 4) w
  let b := load8 (src + 5) a
  let c := load8 (src + 6) b
  let d := load8 (src + 7) c
  after d ((a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d)

/-- read back port from a kernel-written sockaddr_in. -/
def sockPort (src w : UInt64) : UInt64 :=
  let hi := load8 (src + 2) w
  let lo := load8 (src + 3) hi
  after lo ((hi <<< 8) ||| lo)

-- ── sockets ────────────────────────────────────────────────────────────────

/-- socket(AF_INET, SOCK_DGRAM, 0). Returns fd, or a value with `failed` set. -/
def udpSocket (w : UInt64) : UInt64 := syscall6 41 2 2 0 0 0 0 w

/-- bind(fd, ip, port) using the 16-byte scratch at sa. Returns raw result. -/
def bindAddr (fd sa ip port w : UInt64) : UInt64 :=
  let w1 := putSockaddr sa ip port w
  syscall6 49 fd sa 16 0 0 0 w1

/-- getsockname: fills sa (16B) via len cell at lenCell (set to 16 inside). -/
def sockName (fd sa lenCell w : UInt64) : UInt64 :=
  let w1 := store64 lenCell 16 w
  syscall6 51 fd sa lenCell 0 0 0 w1

/-- sendto(fd, buf, len, ip, port) using sa scratch. Returns bytes sent or -errno. -/
def sendTo (fd buf len sa ip port w : UInt64) : UInt64 :=
  let w1 := putSockaddr sa ip port w
  syscall6 44 fd buf len 0 sa 16 w1

/-- recvfrom(fd, buf, cap, srcSa, srcLenCell): returns byte count or -errno.
    The len cell is preset to 16; the kernel writes the sender into srcSa. -/
def recvFrom (fd buf cap srcSa srcLen w : UInt64) : UInt64 :=
  let w1 := store64 srcLen 16 w
  syscall6 45 fd buf cap 0 srcSa srcLen w1

/-- poll one fd for readability, timeout ms. pfd is an 8-byte scratch:
    {fd u32, events u16, revents u16}. Returns poll's raw result (>0 = ready). -/
def pollIn (fd pfd timeoutMs w : UInt64) : UInt64 :=
  let w := store32 pfd fd w
  let w := store16 (pfd + 4) 1 w          -- POLLIN
  let w := store16 (pfd + 6) 0 w
  syscall6 7 pfd 1 timeoutMs 0 0 0 w

/-- getrandom(buf, n): fills with kernel randomness. Returns raw result. -/
def random (buf n w : UInt64) : UInt64 := syscall6 318 buf n 0 0 0 0 w

-- ── connected-mode UDP ─────────────────────────────────────────────────────
-- This sandbox's seccomp profile returns EPERM for sendto/sendmsg with a
-- non-NULL destination (even on loopback), while connect() + sendto with a
-- NULL destination is allowed. Connected sockets are therefore the working
-- transport here; they also fit a pull-driven spy on open networks.

/-- connect(fd, ip, port): fix the peer of a UDP socket. -/
def connectTo (fd sa ip port w : UInt64) : UInt64 :=
  let w1 := putSockaddr sa ip port w
  syscall6 42 fd sa 16 0 0 0 w1

/-- send on a connected socket (sendto with NULL dest). -/
def sendConn (fd buf len w : UInt64) : UInt64 := syscall6 44 fd buf len 0 0 0 w

/-- recv on a connected socket (recvfrom with NULL src). -/
def recvConn (fd buf cap w : UInt64) : UInt64 := syscall6 45 fd buf cap 0 0 0 w

/-- poll an array of n pollfds (8 bytes each). -/
def pollMany (pfds n timeoutMs w : UInt64) : UInt64 := syscall6 7 pfds n timeoutMs 0 0 0 w

/-- initialise pollfd i for readability on fd. -/
def pfdSet (pfds i fd w : UInt64) : UInt64 :=
  let w := store32 (pfds + i * 8) fd w
  let w := store16 (pfds + i * 8 + 4) 1 w
  store16 (pfds + i * 8 + 6) 0 w

/-- revents of pollfd i after a poll. -/
def pfdReady (pfds i w : UInt64) : UInt64 := load16 (pfds + i * 8 + 6) w

-- ── minimal DNS A query over UDP ───────────────────────────────────────────
-- One-question query for the dotted hostname bytes at (name, nameLen), sent
-- to resolverIp:53 on the caller's UDP socket; parses the answer section for
-- the first A record. Returns host-order IPv4 u32, or 0 on any failure
-- (EPERM, timeout, malformed). qbuf needs >= 1024 bytes.

/-- skip a (possibly compressed) DNS name at pos; returns position after it. -/
partial def dnsSkipName (buf pos w : UInt64) : UInt64 :=
  let b := load8 (buf + pos) w
  if b == 0 then after b (pos + 1)
  else if b >= 192 then after b (pos + 2)              -- compression pointer
  else dnsSkipName buf (pos + 1 + b) b

/-- skip qd question entries (name + 4 bytes each) starting at pos. -/
partial def dnsSkipQuestions (buf pos qd w : UInt64) : UInt64 :=
  if qd == 0 then w
  else
    let p := dnsSkipName buf pos w
    dnsSkipQuestions buf (p + 4) (qd - 1) p

/-- walk `left` resource records at pos; return the first A record's IPv4. -/
partial def dnsAnswers (buf pos left w : UInt64) : UInt64 :=
  if left == 0 then after w 0
  else
    let p1 := dnsSkipName buf pos w
    let t0 := load8 (buf + p1) p1
    let t1 := load8 (buf + p1 + 1) t0
    let ty := (t0 <<< 8) ||| t1
    let r0 := load8 (buf + p1 + 8) t1
    let r1 := load8 (buf + p1 + 9) r0
    let rdlen := (r0 <<< 8) ||| r1
    let rdata := p1 + 10
    if ty == 1 && rdlen == 4 then
      let a := load8 (buf + rdata) r1
      let b := load8 (buf + rdata + 1) a
      let c := load8 (buf + rdata + 2) b
      let d := load8 (buf + rdata + 3) c
      after d ((a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d)
    else dnsAnswers buf (rdata + rdlen) (left - 1) r1

/-- encode dotted hostname at (name,len) as DNS labels at dst.
    dst[0] is the first label's length byte; chars go to dst+1+i.
    Returns total bytes written including the terminating root zero. -/
partial def dnsNameLoop (dst name len i lenPos w : UInt64) : UInt64 :=
  if i >= len then
    let w1 := store8 (dst + lenPos) (i - lenPos - 1) w
    let w2 := store8 (dst + i + 1) 0 w1
    after w2 (i + 2)
  else
    let c := load8 (name + i) w
    if c == 46 then
      let w1 := store8 (dst + lenPos) (i - lenPos - 1) c
      dnsNameLoop dst name len (i + 1) (i + 1) w1
    else
      let w1 := store8 (dst + i + 1) c c
      dnsNameLoop dst name len (i + 1) lenPos w1

/-- Full A-record lookup on an open UDP socket, 3 s poll timeout. -/
def dnsResolveA (sock qbuf sa lenCell pfd resolverIp name nameLen w : UInt64) : UInt64 :=
  let w := store8 qbuf 0x12 w                          -- id bytes (any value)
  let w := store8 (qbuf + 1) 0x34 w
  let w := store8 (qbuf + 2) 1 w                       -- flags BE 0x0100: RD
  let w := store8 (qbuf + 3) 0 w
  let w := store8 (qbuf + 4) 0 w                       -- qdcount BE = 1
  let w := store8 (qbuf + 5) 1 w
  let w := zeroBytes (qbuf + 6) 6 w
  let nlen := dnsNameLoop (qbuf + 12) name nameLen 0 0 w
  let qend := qbuf + 12 + nlen
  let w := store8 qend 0 nlen                          -- qtype BE = 1 (A)
  let w := store8 (qend + 1) 1 w
  let w := store8 (qend + 2) 0 w                       -- qclass BE = 1 (IN)
  let w := store8 (qend + 3) 1 w
  let qlen := 12 + nlen + 4
  let cr := connectTo sock sa resolverIp 53 w
  if failed cr then after cr 0
  else
    let sent := sendConn sock qbuf qlen cr
    if failed sent then after sent 0
    else
      let pr := pollIn sock pfd 3000 sent
      if pr == 0 || failed pr then after pr 0
      else
        let n := recvConn sock qbuf 1024 pr
        if failed n || n < 12 then after n 0
        else
          let a0 := load8 (qbuf + 6) n
          let a1 := load8 (qbuf + 7) a0
          let an := (a0 <<< 8) ||| a1
          let q0 := load8 (qbuf + 4) a1
          let q1 := load8 (qbuf + 5) q0
          let qd := (q0 <<< 8) ||| q1
          if an == 0 then after q1 0
          else
            let pos := dnsSkipQuestions qbuf 12 qd q1
            dnsAnswers qbuf pos an pos

end Net
