/-! QUIC v1 client with a TLS 1.3 handshake (RFC 9000/9001/9002, RFC 8446), in pure Lean + lsc
  intrinsics. One connection, one application stream. Supports TLS_AES_128_GCM_SHA256, X25519,
  ed25519 server certificates (CertificateVerify is checked against the certificate's SPKI key;
  the chain is NOT validated, like Solana's SkipServerVerification), and an optional client
  certificate (ed25519, Solana TPU style) when the server sends CertificateRequest.

  All state lives in one mmap'd region `c`; see the offsets below. -/
namespace QC
open LSC Q

-- ── scalar fields (c + offset) ──────────────────────────────────────────
def F_FD : UInt64 := 0
def F_DCL : UInt64 := 8
def F_SCL : UInt64 := 16
def F_STATE : UInt64 := 24       -- 0 sent CH · 1 got SH · 2 client Finished sent · 9 failed
def F_PN : UInt64 := 32          -- +8*space: next packet number to send
def F_RX : UInt64 := 56          -- +8*space: largest received pn + 1
def F_ACKQ : UInt64 := 80        -- +8*space: ack-eliciting packet received, ACK owed
def F_CONTIG : UInt64 := 120     -- +8*space(0,1): contiguous crypto bytes received
def F_PARSED : UInt64 := 136     -- +8*space(0,1): crypto bytes consumed by TLS
def F_TRLEN : UInt64 := 152
def F_CERTREQ : UInt64 := 160
def F_CRCTXLEN : UInt64 := 168
def F_SRVPK : UInt64 := 176
def F_MAXUNI : UInt64 := 184
def F_MAXBIDI : UInt64 := 192
def F_SRXFIN : UInt64 := 208     -- final size + 1 (0 = no FIN yet)
def F_SRXCONTIG : UInt64 := 216
def F_CLOSED : UInt64 := 224
def F_ERR : UInt64 := 232
def F_HSDONE : UInt64 := 240
def F_T0 : UInt64 := 248
def F_THS : UInt64 := 256        -- ns: client Finished sent (handshake complete at the client)
def F_TDONE : UInt64 := 264      -- ns: HANDSHAKE_DONE received (handshake confirmed)
def F_MAXDATA : UInt64 := 272
def F_MAXSD : UInt64 := 280
def F_TXOFF : UInt64 := 288
def F_CWND : UInt64 := 304
def F_INFLIGHT : UInt64 := 312
def F_SSTHRESH : UInt64 := 320
def F_LACKED : UInt64 := 328     -- largest acked 1-RTT pn + 1
def F_RECOV : UInt64 := 336      -- pn starting the current recovery period
def F_PTO : UInt64 := 344        -- deadline (ns)
def F_PTON : UInt64 := 352       -- PTO backoff count
def F_TXDG : UInt64 := 360
def F_RXDG : UInt64 := 368
def F_SID : UInt64 := 384
def F_DCIDSET : UInt64 := 392
def F_FLOOR : UInt64 := 400      -- lowest 1-RTT pn not yet acked or lost
def F_LOST : UInt64 := 408       -- packets declared lost
def F_TXEND : UInt64 := 416
def F_FINSENT : UInt64 := 424
def F_FINACKED : UInt64 := 432
def F_MODE : UInt64 := 440
def F_TXSRC : UInt64 := 448
def F_LQH : UInt64 := 456        -- lost-range queue head / tail
def F_LQT : UInt64 := 464
def F_SRTT : UInt64 := 472
def F_FLIGHTLEN : UInt64 := 480
def F_CHLEN : UInt64 := 488
def F_SPTP_UNI : UInt64 := 496   -- peer transport param initial_max_streams_uni
def F_DEADLINE : UInt64 := 504
def F_ACKED_BYTES : UInt64 := 3512
def F_RETX : UInt64 := 3520
def F_DBG : UInt64 := 3528
def F_KPHASE : UInt64 := 3536
def F_KU : UInt64 := 3544      -- key updates performed
def KNEXT : UInt64 := 0x3200
def A_HDRSAVE : UInt64 := 0x3700
-- ── byte areas ───────────────────────────────────────────────────────────
def A_SA : UInt64 := 512
def A_PFD : UInt64 := 544
def A_DCID : UInt64 := 576
def A_SCID : UInt64 := 608
def A_XPRIV : UInt64 := 640
def A_XPUB : UInt64 := 672
def A_SHARED : UInt64 := 704
def A_RANDOM : UInt64 := 736
def A_SEED : UInt64 := 768
def A_IDPK : UInt64 := 800
def A_SPK : UInt64 := 832
def A_HS : UInt64 := 864
def A_CHS : UInt64 := 896
def A_SHS : UInt64 := 928
def A_MS : UInt64 := 960
def A_CAP : UInt64 := 992
def A_SAP : UInt64 := 1024
def A_TMP : UInt64 := 1056       -- 64
def A_H : UInt64 := 1120         -- 32
def A_EH : UInt64 := 1152        -- SHA-256("")
def A_Z : UInt64 := 1184         -- 32 zero bytes
def A_TS : UInt64 := 1232        -- timespec scratch
def A_ALPN : UInt64 := 1280      -- [len][bytes]
def A_CRCTX : UInt64 := 1600
def A_SPKI : UInt64 := 1900
def A_IP : UInt64 := 1920
def A_RUNS : UInt64 := 0x3000    -- ACK range scratch (16 x 16 B)
def KS (space : UInt64) : UInt64 := 0x1000 + space * 0xA00   -- client keys; server at +0x500
def SC : UInt64 := 0x4000
def EDBUF : UInt64 := 0xA000
def CVBUF : UInt64 := 0xB000
def TR : UInt64 := 0x10000
def CRX (s : UInt64) : UInt64 := 0x20000 + s * 0x20000
def HAVE (s : UInt64) : UInt64 := 0x30000 + s * 0x20000
def TXF : UInt64 := 0x60000
def TXP : UInt64 := 0x64000
def RXD : UInt64 := 0x68000
def FLIGHT : UInt64 := 0x80000
def LQ : UInt64 := 0x88000       -- lost ranges: 16 B entries (off, len|fin<<63), 2048 slots
def PNB (s : UInt64) : UInt64 := if s == 2 then 0xB0000 else 0x90000 + s * 0x1000
def SRX : UInt64 := 0x100000
def SRXH : UInt64 := 0x200000
def SENT : UInt64 := 0x300000    -- 32 B per 1-RTT pn: off, len|fin<<63, size|state<<56, time
def REGION : UInt64 := 0xC00000

def ld (c f w : UInt64) : UInt64 := load64 (c + f) w
def st (c f v w : UInt64) : UInt64 := store64 (c + f) v w
def now (c w : UInt64) : UInt64 := Sys.nowNs (c + A_TS) w

-- ── cursor-style writers: the returned cursor is also the effect token ──
def w8 (p v : UInt64) : UInt64 := after (store8 p v p) (p + 1)
def w16 (p v : UInt64) : UInt64 := after (put16 p v p) (p + 2)
def w24 (p v : UInt64) : UInt64 :=
  let w := store8 p (v >>> 16) p
  let w := put16 (p + 1) (v &&& 0xffff) w
  after w (p + 3)
def w32 (p v : UInt64) : UInt64 := after (put32 p v p) (p + 4)
def wv (p v : UInt64) : UInt64 := after (putVar p v p) (p + varLen v)
def wcp (p src n : UInt64) : UInt64 := after (CU.copy p src n p) (p + n)
def be24 (p w : UInt64) : UInt64 := let a := load8 p w; (a <<< 16) ||| be16 (p + 1) a

partial def memEq (a b n w : UInt64) : UInt64 :=
  if n == 0 then after w 1 else
    let x := load8 a w
    let y := load8 b x
    if x != y then after y 0 else memEq (a + 1) (b + 1) (n - 1) y

-- ── transcript ──────────────────────────────────────────────────────────
def trAppend (c src n w : UInt64) : UInt64 :=
  let l := ld c F_TRLEN w
  let w := CU.copy (c + TR + l) src n l
  st c F_TRLEN (l + n) w
def trHash (c out w : UInt64) : UInt64 :=
  let l := ld c F_TRLEN w
  Sha2.sha256Raw (c + TR) l out l

-- ── packet numbers received (bitmaps) and ACK frames ────────────────────
def pnMax (s : UInt64) : UInt64 := if s == 2 then 524288 else 32768
def setPn (c s pn w : UInt64) : UInt64 :=
  if pn >= pnMax s then w else
    let a := c + PNB s + (pn >>> 3)
    let x := load8 a w
    store8 a (x ||| ((1 : UInt64) <<< (pn &&& 7))) x
def hasPn (c s pn w : UInt64) : UInt64 :=
  if pn >= pnMax s then after w 0 else (load8 (c + PNB s + (pn >>> 3)) w >>> (pn &&& 7)) &&& 1

/-- scan down from i collecting runs of received pns into A_RUNS; returns run count -/
partial def runs (c s i stop k inRun hi w : UInt64) : UInt64 :=
  let b := hasPn c s i w
  let r := c + A_RUNS
  if b == 1 then
    let (k, hi) := if inRun == 1 then (k, hi) else (k, i)
    if i == stop then
      let w := store64 (r + 16 * k) hi b
      let w := store64 (r + 16 * k + 8) i w
      after w (k + 1)
    else runs c s (i - 1) stop k 1 hi b
  else
    let (k', w') := if inRun == 1 then
        let w := store64 (r + 16 * k) hi b
        let w := store64 (r + 16 * k + 8) (i + 1) w
        (k + 1, w)
      else (k, b)
    if i == stop || k' == 16 then after w' k' else runs c s (i - 1) stop k' 0 0 w'

partial def ackRanges (c p k i w : UInt64) : UInt64 :=
  if i == k then after w p else
    let r := c + A_RUNS
    let phi := load64 (r + 16 * (i - 1) + 8) w     -- previous run's low
    let hi := load64 (r + 16 * i) phi
    let lo := load64 (r + 16 * i + 8) hi
    let p := wv (after lo p) (phi - hi - 2)
    let p := wv p (hi - lo)
    ackRanges c p k (i + 1) p

/-- append an ACK frame for space s at p; returns new cursor -/
def ackFrame (c s p : UInt64) : UInt64 :=
  let n := ld c (F_RX + 8 * s) p
  if n == 0 then after n p else
  let largest := n - 1
  let stop := if largest > 2048 then largest - 2048 else 0
  let k := runs c s largest stop 0 0 0 n
  let r := c + A_RUNS
  let hi := load64 r k
  let lo := load64 (r + 8) hi
  let p := w8 (after lo p) 2
  let p := wv p hi
  let p := wv p 0
  let p := wv p (k - 1)
  let p := wv p (hi - lo)
  ackRanges c p k 1 p

-- ── sending ─────────────────────────────────────────────────────────────
/-- protect and send frames [f, f+flen) in space s (0 Initial, 1 Handshake, 2 1-RTT).
    Initial packets are padded so the datagram is ≥ 1200 bytes. Returns the packet number. -/
def sendPkt (c s f flen w : UInt64) : UInt64 :=
  let pn := ld c (F_PN + 8 * s) w
  let w := st c (F_PN + 8 * s) (pn + 1) pn
  let dcl := ld c F_DCL w
  let scl := ld c F_SCL dcl
  let t := c + TXP
  let hl : UInt64 := if s == 2 then 1 + dcl + 4 else 7 + dcl + scl + (if s == 0 then 1 else 0) + 2 + 4
  let plen0 := if flen < 4 then 4 else flen
  let plen := if s == 0 && hl + plen0 + 16 < 1200 then 1200 - hl - 16 else plen0
  let p := if s == 2 then
      let kp := ld c F_KPHASE scl
      let p := w8 (after kp t) ((0x43 : UInt64) ||| (kp <<< 2))
      wcp p (c + A_DCID) dcl
    else
      let p := w8 (after scl t) (if s == 0 then 0xc3 else 0xe3)
      let p := w32 p 1
      let p := w8 p dcl
      let p := wcp p (c + A_DCID) dcl
      let p := w8 p scl
      let p := wcp p (c + A_SCID) scl
      let p := if s == 0 then w8 p 0 else p
      w16 p ((4 + plen + 16) ||| 0x4000)
  let p := w32 p (pn &&& 0xffffffff)
  let w := CU.copy p f flen p
  let w := CU.zero (p + flen) (plen - flen) w
  let w := protect (c + KS s) t (hl - 4) 4 pn plen w
  let fd := ld c F_FD w
  let r := Sys.send fd t (hl + plen + 16) fd
  let d := ld c F_TXDG r
  let w := st c F_TXDG (d + 1) d
  after w pn

/-- ACK-only packet for space s if one is owed -/
def sendAck (c s w : UInt64) : UInt64 :=
  let q := ld c (F_ACKQ + 8 * s) w
  if q == 0 then after q w else
    let f := c + TXF
    let p := ackFrame c s (after q f)
    let w := st c (F_ACKQ + 8 * s) 0 p
    sendPkt c s f (p - f) w

-- ── ClientHello ─────────────────────────────────────────────────────────
def tp (p id v : UInt64) : UInt64 :=
  let p := wv p id
  let p := wv p (varLen v)
  wv p v

def buildCH (c w : UInt64) : UInt64 :=
  let b := c + TR
  let p := w8 (after w b) 1
  let p := p + 3
  let p := w16 p 0x0303
  let p := wcp p (c + A_RANDOM) 32
  let p := w8 p 0
  let p := w16 p 2
  let p := w16 p 0x1301
  let p := w16 p 0x0100
  let extLenAt := p
  let p := p + 2
  let e0 := p
  -- server_name "localhost"
  let p := w16 p 0
  let p := w16 p 14
  let p := w16 p 12
  let p := w8 p 0
  let p := w16 p 9
  let p := wcp p (strData "localhost") 9
  -- supported_groups: x25519
  let p := w16 p 0x000a
  let p := w16 p 4
  let p := w16 p 2
  let p := w16 p 0x001d
  -- signature_algorithms: ed25519
  let p := w16 p 0x000d
  let p := w16 p 4
  let p := w16 p 2
  let p := w16 p 0x0807
  -- supported_versions: TLS 1.3
  let p := w16 p 0x002b
  let p := w16 p 3
  let p := w8 p 2
  let p := w16 p 0x0304
  -- key_share: x25519
  let p := w16 p 0x0033
  let p := w16 p 38
  let p := w16 p 36
  let p := w16 p 0x001d
  let p := w16 p 32
  let p := wcp p (c + A_XPUB) 32
  -- ALPN
  let al := load8 (c + A_ALPN) p
  let p := w16 (after al p) 0x0010
  let p := w16 p (al + 3)
  let p := w16 p (al + 1)
  let p := w8 p al
  let p := wcp p (c + A_ALPN + 1) al
  -- quic_transport_parameters
  let p := w16 p 0x0039
  let tpLenAt := p
  let p := p + 2
  let t0 := p
  let p := tp p 0x01 30000
  let p := tp p 0x04 0x4000000
  let p := tp p 0x05 0x1000000
  let p := tp p 0x06 0x1000000
  let p := tp p 0x07 0x1000000
  let p := tp p 0x08 16
  let p := tp p 0x09 16
  let scl := ld c F_SCL p
  let p := wv (after scl p) 0x0f
  let p := wv p scl
  let p := wcp p (c + A_SCID) scl
  let w := put16 tpLenAt (p - t0) p
  let w := put16 extLenAt (p - e0) w
  let n := p - b
  let w := store8 (b + 1) ((n - 4) >>> 16) w
  let w := put16 (b + 2) ((n - 4) &&& 0xffff) w
  let w := st c F_TRLEN n w
  st c F_CHLEN n w

/-- (re)send the ClientHello in an Initial packet -/
def sendCH (c w : UInt64) : UInt64 :=
  let n := ld c F_CHLEN w
  let f := c + TXF
  let p := w8 (after n f) 6
  let p := wv p 0
  let p := wv p n
  let p := wcp p (c + TR) n
  sendPkt c 0 f (p - f) p

-- ── TLS 1.3 key schedule (RFC 8446 §7.1) ────────────────────────────────
def hsKeys (c w : UInt64) : UInt64 :=
  let sc := c + SC
  let z := c + A_Z
  let w := CU.zero z 32 w
  let w := Sha2.sha256Raw z 0 (c + A_EH) w
  let early := c + A_TMP
  let w := Hk.extract z 32 z 32 early sc w
  let der := c + A_TMP + 32
  let w := Hk.expandLabel early "derived" (c + A_EH) 32 der 32 sc w
  let w := Hk.extract der 32 (c + A_SHARED) 32 (c + A_HS) sc w
  let w := trHash c (c + A_H) w
  let w := Hk.expandLabel (c + A_HS) "c hs traffic" (c + A_H) 32 (c + A_CHS) 32 sc w
  let w := Hk.expandLabel (c + A_HS) "s hs traffic" (c + A_H) 32 (c + A_SHS) 32 sc w
  let w := deriveKeys (c + KS 1) (c + A_CHS) sc w
  let w := deriveKeys (c + KS 1 + 0x500) (c + A_SHS) sc w
  let w := Hk.expandLabel (c + A_HS) "derived" (c + A_EH) 32 der 32 sc w
  Hk.extract der 32 z 32 (c + A_MS) sc w

/-- application traffic secrets from the transcript through server Finished -/
def apKeys (c w : UInt64) : UInt64 :=
  let sc := c + SC
  let w := trHash c (c + A_H) w
  let w := Hk.expandLabel (c + A_MS) "c ap traffic" (c + A_H) 32 (c + A_CAP) 32 sc w
  let w := Hk.expandLabel (c + A_MS) "s ap traffic" (c + A_H) 32 (c + A_SAP) 32 sc w
  let w := deriveKeys (c + KS 2) (c + A_CAP) sc w
  deriveKeys (c + KS 2 + 0x500) (c + A_SAP) sc w

/-- verify_data = HMAC(Expand-Label(base, "finished", "", 32), H(transcript)) → out -/
def finishedMac (c base out w : UInt64) : UInt64 :=
  let sc := c + SC
  let fk := c + A_TMP
  let w := Hk.expandLabel base "finished" 0 0 fk 32 sc w
  let w := trHash c (c + A_H) w
  Hk.hmac fk 32 (c + A_H) 32 out sc w

/-- CertificateVerify content: 64 spaces ‖ context string ‖ 0 ‖ H(transcript) → CVBUF; len 130 -/
def cvContent (c : UInt64) (ctxStr : @& String) (w : UInt64) : UInt64 :=
  let b := c + CVBUF
  let w := CU.fill b 0x20 64 w
  let w := CU.copy (b + 64) (strData ctxStr) 33 w
  let w := store8 (b + 97) 0 w
  trHash c (b + 98) w

-- ── server flight parsing ────────────────────────────────────────────────
partial def findExt (p endp typ w : UInt64) : UInt64 :=
  if p + 4 > endp then after w 0 else
    let t := be16 p w
    let l := be16 (p + 2) t
    if t == typ then after l (p + 4) else findExt (p + 4 + l) endp typ l

/-- ServerHello body at b (len n): checks the suite, takes the x25519 share. 1 = ok -/
def onServerHello (c b n w : UInt64) : UInt64 :=
  let sl := load8 (b + 34) w
  let cs := be16 (b + 35 + sl) sl
  let el := be16 (b + 38 + sl) cs
  let e := b + 40 + sl
  let ks := findExt e (e + el) 0x0033 el
  if cs != 0x1301 || ks == 0 then after ks 0 else
    let g := be16 ks ks
    let kl := be16 (ks + 2) g
    if g != 0x001d || kl != 32 then after kl 0 else
      let w := X25519.x25519 (c + A_XPRIV) (ks + 4) (c + A_SHARED) kl
      after w 1

partial def tpParse (c p endp w : UInt64) : UInt64 :=
  if p >= endp then w else
    let id := getVar p w
    let p := p + vlen p id
    let l := getVar p p
    let p := p + vlen p l
    let v := if l > 0 && l <= 8 then getVar p p else 0
    let w := if id == 0x04 then st c F_MAXDATA v (after v p)
      else if id == 0x06 then st c F_MAXSD v (after v p)
      else if id == 0x09 then st c F_SPTP_UNI v (after v p)
      else after v p
    tpParse c (p + l) endp w

partial def findSpki (c p endp w : UInt64) : UInt64 :=
  if p + 44 > endp then after w 0 else
    let e := memEq p (c + A_SPKI) 12 w
    if e == 1 then after e (p + 12) else findSpki c (p + 1) endp e

/-- client's second flight (Certificate + CertificateVerify if requested, Finished) → FLIGHT;
    appended to the transcript. Returns flight length. -/
def buildFlight (c w : UInt64) : UInt64 :=
  let f := c + FLIGHT
  let req := ld c F_CERTREQ w
  let p := if req == 1 then
      let m := f
      let cl := ld c F_CRCTXLEN req
      let p := w8 (after cl m) 11
      let p := w24 p (1 + cl + 3 + 3 + CERT_LEN + 2)
      let p := w8 p cl
      let p := wcp p (c + A_CRCTX) cl
      let p := w24 p (3 + CERT_LEN + 2)
      let p := w24 p CERT_LEN
      let p := after (certDer p (c + A_IDPK) p) (p + CERT_LEN)
      let p := w16 p 0
      let w := trAppend c m (p - m) p
      let w := cvContent c "TLS 1.3, client CertificateVerify" w
      let m2 := p
      let p := w8 (after w p) 15
      let p := w24 p 68
      let p := w16 p 0x0807
      let p := w16 p 64
      let w := Ed.sign (c + A_SEED) (c + A_IDPK) (c + CVBUF) 130 p (c + EDBUF) p
      let p := after w (p + 64)
      let w := trAppend c m2 (p - m2) p
      after w p
    else after req f
  let m3 := p
  let p := w8 p 20
  let p := w24 p 32
  let w := finishedMac c (c + A_CHS) p p
  let p := after w (p + 32)
  let w := trAppend c m3 (p - m3) p
  after w (p - f)

/-- process one complete handshake message (type t, body b, length n) at Handshake level.
    Returns 1 to continue, 0 on fatal error. -/
def onHsMsg (c t b n w : UInt64) : UInt64 :=
  if t == 8 then        -- EncryptedExtensions
    let el := be16 b w
    let tpx := findExt (b + 2) (b + 2 + el) 0x0039 el
    let tl := if tpx == 0 then 0 else be16 (tpx - 2) tpx
    let w := if tpx == 0 then after tl w else tpParse c tpx (tpx + tl) tl
    after w 1
  else if t == 13 then  -- CertificateRequest
    let cl := load8 b w
    let w := st c F_CERTREQ 1 cl
    let w := st c F_CRCTXLEN cl w
    let w := CU.copy (c + A_CRCTX) (b + 1) cl w
    after w 1
  else if t == 11 then  -- Certificate: SPKI ed25519 key of the end-entity certificate
    let cl := load8 b w
    let e := b + 1 + cl + 3
    let certLen := be24 e cl
    let cert := e + 3
    let k := findSpki c cert (cert + certLen) certLen
    if k == 0 then after k 0 else
      let w := CU.copy (c + A_SPK) k 32 k
      let w := st c F_SRVPK 1 w
      after w 1
  else if t == 15 then  -- CertificateVerify (transcript excludes this message)
    let alg := be16 b w
    let sl := be16 (b + 2) alg
    let pk := ld c F_SRVPK sl
    if alg != 0x0807 || sl != 64 || pk != 1 then after pk 0 else
      let w := cvContent c "TLS 1.3, server CertificateVerify" pk
      Ed.verifyStrict (c + A_SPK) (c + CVBUF) 130 (b + 4) (c + EDBUF) w
  else if t == 20 then  -- Finished
    let w := finishedMac c (c + A_SHS) (c + A_TMP + 32) w
    memEq (c + A_TMP + 32) b 32 w
  else after w 1

def hsHdr (q w : UInt64) : UInt64 := be24 (q + 1) w

/-- consume complete TLS messages in the Handshake-level crypto stream -/
partial def tlsHs (c w : UInt64) : UInt64 :=
  let pos := ld c (F_PARSED + 8) w
  let hv := ld c (F_CONTIG + 8) pos
  let st0 := ld c F_STATE hv
  if st0 != 1 || pos + 4 > hv then after st0 w else
    let q := c + CRX 1 + pos
    let t := load8 q st0
    let n := hsHdr q t
    if pos + 4 + n > hv then after n w else
      let ok := onHsMsg c t (q + 4) n n
      if ok != 1 then st c F_STATE 9 ok else
        let w := trAppend c q (4 + n) ok
        let w := st c (F_PARSED + 8) (pos + 4 + n) w
        if t == 20 then
          -- server Finished verified: application keys, our flight, done
          let w := apKeys c w
          let fl := buildFlight c w
          let w := st c F_FLIGHTLEN fl fl
          let f := c + TXF
          let p := ackFrame c 1 (after w f)
          let p := w8 p 6
          let p := wv p 0
          let p := wv p fl
          let p := wcp p (c + FLIGHT) fl
          let w := st c (F_ACKQ + 8) 0 p
          let w := sendPkt c 1 f (p - f) w
          let w := st c F_STATE 2 w
          let tn := now c w
          st c F_THS tn tn
        else tlsHs c w

/-- Initial-level crypto: the ServerHello -/
def tlsInit (c w : UInt64) : UInt64 :=
  let st0 := ld c F_STATE w
  let hv := ld c F_CONTIG st0
  if st0 != 0 || hv < 4 then after hv w else
    let q := c + CRX 0
    let t := load8 q hv
    let n := hsHdr q t
    if 4 + n > hv then after n w else
      if t != 2 then st c F_STATE 9 n else
        let ok := onServerHello c (q + 4) n n
        if ok != 1 then st c F_STATE 9 ok else
          let w := trAppend c q (4 + n) ok
          let w := st c F_PARSED (4 + n) w
          let w := hsKeys c w
          st c F_STATE 1 w

-- ── receive: crypto/stream reassembly ───────────────────────────────────
partial def advance (hv i lim w : UInt64) : UInt64 :=
  if i >= lim then after w i else
    let b := load8 (hv + i) w
    if b == 0 then after b i else advance hv (i + 1) lim b

def onCrypto (c s off data n w : UInt64) : UInt64 :=
  if s > 1 || off > 0x10000 || n > 0x10000 || off + n > 0x10000 then w else
    let w := CU.copy (c + CRX s + off) data n w
    let w := CU.fill (c + HAVE s + off) 1 n w
    let g := ld c (F_CONTIG + 8 * s) w
    let g2 := advance (c + HAVE s) g 0x10000 g
    st c (F_CONTIG + 8 * s) g2 g2

def onStream (c off data n fin w : UInt64) : UInt64 :=
  if off > 0x100000 || n > 0x100000 || off + n > 0x100000 then w else
    let w := CU.copy (c + SRX + off) data n w
    let w := CU.fill (c + SRXH + off) 1 n w
    let w := if fin == 1 then st c F_SRXFIN (off + n + 1) w else w
    let g := ld c F_SRXCONTIG w
    let g2 := advance (c + SRXH) g 0x100000 g
    st c F_SRXCONTIG g2 g2

-- ── 1-RTT sent-packet table, ACK processing, loss, congestion ───────────
def ent (c pn : UInt64) : UInt64 := c + SENT + 32 * (pn &&& 0x3ffff)
def lqPush (c off lf w : UInt64) : UInt64 :=
  let t := ld c F_LQT w
  let e := c + LQ + 16 * (t &&& 2047)
  let w := store64 e off t
  let w := store64 (e + 8) lf w
  st c F_LQT (t + 1) w

/-- mark one 1-RTT pn acked; NewReno window growth -/
def ackOne (c pn w : UInt64) : UInt64 :=
  let e := ent c pn
  let sz := load64 (e + 16) w
  if sz >>> 56 != 1 then after sz w else
    let size := sz &&& 0xffffffffffff
    let w := store64 (e + 16) (size ||| ((2 : UInt64) <<< 56)) sz
    let inf := ld c F_INFLIGHT w
    let w := st c F_INFLIGHT (inf - size) inf
    let cw := ld c F_CWND w
    let ss := ld c F_SSTHRESH cw
    let pnR := ld c F_RECOV ss
    let grow := if pn < pnR then 0 else if cw < ss then size else (1200 * size) / cw
    let w := st c F_CWND (cw + grow) pnR
    let lf := load64 (e + 8) w
    let ab := ld c F_ACKED_BYTES lf
    let w := st c F_ACKED_BYTES (ab + (lf &&& 0xffffffff)) ab
    if lf >>> 63 == 1 then st c F_FINACKED 1 w else w

partial def ackSpanGo (c lo hi w : UInt64) : UInt64 :=
  if lo > hi then w else ackSpanGo c (lo + 1) hi (ackOne c lo w)
/-- ack [lo, hi], clamped to packet numbers actually sent (a hostile peer cannot force work) -/
def ackSpan (c lo hi w : UInt64) : UInt64 :=
  let np := ld c (F_PN + 16) w
  if np == 0 || lo >= np || hi < lo then after np w else
    ackSpanGo c lo (if hi >= np then np - 1 else hi) np

/-- packet-threshold loss detection (kPacketThreshold = 3) and floor advance -/
partial def detectLoss (c pn lim w : UInt64) : UInt64 :=
  if pn >= lim then st c F_FLOOR pn w else
    let e := ent c pn
    let sz := load64 (e + 16) w
    let state := sz >>> 56
    if state == 1 then
      let size := sz &&& 0xffffffffffff
      let w := store64 (e + 16) (size ||| ((3 : UInt64) <<< 56)) sz
      let off := load64 e w
      let lf := load64 (e + 8) off
      let w := lqPush c off lf lf
      let inf := ld c F_INFLIGHT w
      let w := st c F_INFLIGHT (inf - size) inf
      let lo := ld c F_LOST w
      let w := st c F_LOST (lo + 1) lo
      let rs := ld c F_RECOV w
      let w := if pn >= rs then
          let cw := ld c F_CWND rs
          let ncw := if cw / 2 < 2400 then 2400 else cw / 2
          let w := st c F_CWND ncw cw
          let w := st c F_SSTHRESH ncw w
          let np := ld c (F_PN + 16) w
          st c F_RECOV np np
        else w
      detectLoss c (pn + 1) lim w
    else detectLoss c (pn + 1) lim sz

/-- ACK frame at p in space s; returns cursor past it -/
partial def ackRangesRx (c s p n hi w : UInt64) : UInt64 :=
  if n == 0 then after w p else
    let gap := getVar p w
    let p := p + vlen p gap
    let len := getVar p p
    let p := p + vlen p len
    let hi2 := hi - gap - 2
    let lo2 := hi2 - len
    let fl := ld c F_FLOOR p
    let w := if s == 2 then ackSpan c (if lo2 < fl then fl else lo2) hi2 fl else fl
    ackRangesRx c s p (n - 1) lo2 w

def onAck (c s p typ w : UInt64) : UInt64 :=
  let largest := getVar p w
  let p := p + vlen p largest
  let dl := getVar p p
  let p := p + vlen p dl
  let cnt := getVar p p
  let p := p + vlen p cnt
  let fr := getVar p p
  let p := p + vlen p fr
  let lo := largest - fr
  let cnt := if cnt > 256 then 256 else cnt
  let dbg := ld c F_DBG p
  let w := if dbg != 0 && s == 2 then
      let w := writeStr 1 "ack largest=" dbg
      let w := PP.printU64 largest w
      let w := writeStr 1 " first=" w
      let w := PP.printU64 fr w
      let w := writeStr 1 " cnt=" w
      let w := PP.printU64 cnt w
      let w := writeStr 1 " typ=" w
      let w := PP.printU64 typ w
      let la := ld c F_LACKED w
      let w := writeStr 1 " lacked=" la
      let w := PP.printU64 la w
      let fl := ld c F_FLOOR w
      let w := writeStr 1 " floor=" fl
      let w := PP.printU64 fl w
      let inf := ld c F_INFLIGHT w
      let w := writeStr 1 " inflight=" inf
      let w := PP.printU64 inf w
      let cw := ld c F_CWND w
      let w := writeStr 1 " cwnd=" cw
      let w := PP.printU64 cw w
      writeStr 1 "\n" w
    else after dbg p
  let p := after w p
  let w := if s == 2 then
      let la := ld c F_LACKED p
      let np := ld c (F_PN + 16) la
      let w := if largest + 1 > la && largest < np then
          -- RTT sample from the newly largest acked packet
          let tsent := load64 (ent c largest + 24) la
          let tn := now c tsent
          let srtt := ld c F_SRTT tn
          let sample := tn - tsent
          let ns := if srtt == 0 then sample else (7 * srtt + sample) / 8
          let w := st c F_SRTT ns srtt
          let w := st c F_PTO (tn + 2 * ns + 20000000) w
          st c F_LACKED (largest + 1) w
        else after np p
      let fl := ld c F_FLOOR w
      let w := ackSpan c (if lo < fl then fl else lo) largest fl
      let w := st c F_PTON 0 w
      after w p
    else p
  let p := ackRangesRx c s p cnt lo w
  let p := if typ == 3 then
      let a := getVar p p
      let p := p + vlen p a
      let b := getVar p p
      let p := p + vlen p b
      let d := getVar p p
      p + vlen p d
    else p
  p

/-- parse the frames of one decrypted packet; returns 1 if ack-eliciting, 2+ on close -/
partial def frames (c s p endp ae w : UInt64) : UInt64 :=
  if p >= endp then after w ae else
  let t := load8 p w
  let q := p + 1
  if t == 0 then frames c s q endp ae t
  else if t == 1 then frames c s q endp 1 t
  else if t == 2 || t == 3 then
    let q := onAck c s q t t
    frames c s q endp ae q
  else if t == 6 then
    let off := getVar q t
    let q := q + vlen q off
    let n := getVar q q
    let q := q + vlen q n
    if q > endp || n > endp - q then after n 3 else
    let w := onCrypto c s off q n n
    frames c s (q + n) endp 1 w
  else if t >= 8 && t <= 15 then
    let id := getVar q t
    let q := q + vlen q id
    let off := if t &&& 4 != 0 then getVar q q else 0
    let q := if t &&& 4 != 0 then q + vlen q off else q
    let n := if t &&& 2 != 0 then getVar q q else (if q > endp then 0 else endp - q)
    let q := if t &&& 2 != 0 then q + vlen q n else q
    if q > endp || n > endp - q then after n 3 else
    let w := onStream c off q n (t &&& 1) n
    frames c s (q + n) endp 1 w
  else if t == 0x1e then
    let w := st c F_HSDONE 1 t
    let tn := now c w
    let w := st c F_TDONE tn tn
    frames c s q endp 1 w
  else if t == 0x1c || t == 0x1d then
    let code := getVar q t
    let w := st c F_ERR code code
    let w := st c F_CLOSED 1 w
    after w 2
  else if t == 0x13 then
    let v := getVar q t
    let w := st c F_MAXUNI v v
    frames c s (q + vlen q w) endp 1 w
  else if t == 0x12 then
    let v := getVar q t
    let w := st c F_MAXBIDI v v
    frames c s (q + vlen q w) endp 1 w
  else if t == 0x10 then
    let v := getVar q t
    let m := ld c F_MAXDATA v
    let w := if v > m then st c F_MAXDATA v m else m
    frames c s (q + vlen q w) endp 1 w
  else if t == 0x11 then
    let id := getVar q t
    let q := q + vlen q id
    let v := getVar q q
    let sid := ld c F_SID v
    let m := ld c F_MAXSD sid
    let w := if id == sid && v > m then st c F_MAXSD v m else m
    frames c s (q + vlen q w) endp 1 w
  else if t == 0x14 || t == 0x16 || t == 0x17 || t == 0x19 then
    let v := getVar q t
    frames c s (q + vlen q v) endp 1 v
  else if t == 0x04 then
    let a := getVar q t
    let q := q + vlen q a
    let b := getVar q q
    let q := q + vlen q b
    let d := getVar q q
    frames c s (q + vlen q d) endp 1 d
  else if t == 0x05 || t == 0x15 then
    let a := getVar q t
    let q := q + vlen q a
    let b := getVar q q
    frames c s (q + vlen q b) endp 1 b
  else if t == 0x07 then
    let n := getVar q t
    frames c s (q + vlen q n + n) endp 1 n
  else if t == 0x18 then
    let a := getVar q t
    let q := q + vlen q a
    let b := getVar q q
    let q := q + vlen q b
    let l := load8 q b
    frames c s (q + 1 + l + 16) endp 1 l
  else if t == 0x1a || t == 0x1b then frames c s (q + 8) endp 1 t
  else if t == 0x30 then frames c s endp endp 1 t
  else if t == 0x31 then
    let n := getVar q t
    frames c s (q + vlen q n + n) endp 1 n
  else after t 3     -- unknown frame type: stop parsing this packet

/-- RFC 9001 §6: next-generation AEAD key/iv from secret' = Expand-Label(secret, "quic ku");
    the header-protection key is unchanged -/
def kuKeys (ks sc w : UInt64) : UInt64 :=
  let t := sc + 15000
  let w := Hk.expandLabel (ks + 1040) "quic ku" 0 0 t 32 sc w
  let w := CU.copy (ks + 1040) t 32 w
  let s := ks + 1040
  let w := Hk.expandLabel s "quic key" 0 0 (ks + 1072) 16 sc w
  let w := Hk.expandLabel s "quic iv" 0 0 (ks + 1024) 12 sc w
  Aes.gcmInit ks (ks + 1072) w

/-- 1-RTT unprotect with key-update detection -/
def unprotect1 (c p endp ex w : UInt64) : UInt64 :=
  let scl := ld c F_SCL w
  let w := CU.copy (c + A_HDRSAVE) p (1 + scl + 4) scl
  let r := unprotect (c + KS 2 + 0x500) p (1 + scl) endp ex w
  if r != 0 then after r r else
    let b := load8 p r
    let ph := ld c F_KPHASE b
    if (b >>> 2) &&& 1 == ph then after ph 0 else
      let w := CU.copy p (c + A_HDRSAVE) (1 + scl + 4) ph
      let w := CU.copy (c + KNEXT) (c + KS 2 + 0x500) 1152 w
      let w := kuKeys (c + KNEXT) (c + SC) w
      let r2 := unprotect (c + KNEXT) p (1 + scl) endp ex w
      if r2 == 0 then after r2 0 else
        let w := CU.copy (c + KS 2 + 0x500) (c + KNEXT) 1152 r2
        let w := kuKeys (c + KS 2) (c + SC) w
        let w := st c F_KPHASE (ph ^^^ 1) w
        let k := ld c F_KU w
        let w := st c F_KU (k + 1) k
        after w r2

/-- process one datagram [p, endp) of possibly coalesced packets -/
partial def datagram (c p endp w : UInt64) : UInt64 :=
  if p + 20 > endp then w else
  let b0 := load8 p w
  if b0 &&& 0x80 != 0 then
    let ver := be32 (p + 1) b0
    let dl := load8 (p + 5) ver
    let sl := load8 (p + 6 + dl) dl
    let sp := p + 7 + dl
    let typ := (b0 >>> 4) &&& 3
    if ver != 1 || typ == 1 || typ == 3 then after sl w else
    let q := sp + sl
    let q := if typ == 0 then
        let tl := getVar q q
        q + vlen q tl + tl
      else q
    let len := getVar q q
    let pnOff := q + vlen q len - p
    let pend := p + pnOff + len
    let s : UInt64 := if typ == 0 then 0 else 1
    -- adopt the server's source connection ID from its first Initial
    let ds := ld c F_DCIDSET pend
    let w := if typ == 0 && ds == 0 then
        let w := CU.copy (c + A_DCID) sp sl ds
        let w := st c F_DCL sl w
        st c F_DCIDSET 1 w
      else after ds w
    let stt := ld c F_STATE w
    if s == 1 && stt == 0 then datagram c pend endp stt else
    let ex := ld c (F_RX + 8 * s) stt
    let r := unprotect (c + KS s + 0x500) p pnOff (if pend > endp then endp else pend) ex ex
    if r == 0 then datagram c pend endp r else
      let pn := r &&& 0x1fffffffffffffff
      let pl := (r >>> 62) + 1
      let w := setPn c s pn r
      let w := if pn + 1 > ex then st c (F_RX + 8 * s) (pn + 1) w else w
      let ae := frames c s (p + pnOff + pl) (pend - 16) 0 w
      let w := if ae == 1 then st c (F_ACKQ + 8 * s) 1 ae else after ae w
      datagram c pend endp w
  else
    let stt := ld c F_STATE w
    if stt != 2 then after stt w else
    let scl := ld c F_SCL stt
    let ex := ld c (F_RX + 16) scl
    let r := unprotect1 c p endp ex ex
    let dbg := ld c F_DBG r
    let r := if r == 0 && dbg != 0 then
        let b := load8 p dbg
        let w := writeStr 1 "drop short b0=" b
        let w := PP.printU64 b w
        let w := writeStr 1 " len=" w
        let w := PP.printU64 (endp - p) w
        after (writeStr 1 "\n" w) r
      else after dbg r
    if r == 0 then after r w else
      let pn := r &&& 0x1fffffffffffffff
      let pl := (r >>> 62) + 1
      let w := setPn c 2 pn r
      let w := if pn + 1 > ex then st c (F_RX + 16) (pn + 1) w else w
      let ae := frames c 2 (p + 1 + scl + pl) (endp - 16) 0 w
      if ae == 1 then st c (F_ACKQ + 16) 1 ae else after ae w

-- ── application stream sending ──────────────────────────────────────────
def MSS : UInt64 := 1150

/-- one STREAM packet for [off, off+n) (+FIN). Records it in the sent table. -/
def sendChunk (c off n fin w : UInt64) : UInt64 :=
  let f := c + TXF
  let q := ld c (F_ACKQ + 16) w
  let p := if q == 1 then ackFrame c 2 (after q f) else after q f
  let w := st c (F_ACKQ + 16) 0 p
  let sid := ld c F_SID w
  let p := w8 (after sid p) (0x0e ||| fin)
  let p := wv p sid
  let p := wv p off
  let p := wv p n
  let src := ld c F_TXSRC p
  let p := wcp (after src p) (src + off) n
  let flen := p - f
  let pn := sendPkt c 2 f flen p
  let size := flen + 1 + 8 + 4 + 16 + 28
  let e := ent c pn
  let w := store64 e off pn
  let w := store64 (e + 8) (n ||| (fin <<< 63)) w
  let w := store64 (e + 16) (size ||| ((1 : UInt64) <<< 56)) w
  let tn := now c w
  let w := store64 (e + 24) tn tn
  let inf := ld c F_INFLIGHT w
  st c F_INFLIGHT (inf + size) inf

def canSend (c w : UInt64) : UInt64 :=
  let inf := ld c F_INFLIGHT w
  let cw := ld c F_CWND inf
  if inf + 1300 <= cw then after cw 1 else after cw 0

/-- drain the lost queue, then send new data while the congestion and flow windows allow -/
partial def pump (c budget w : UInt64) : UInt64 :=
  if budget == 0 then w else
  let ok := canSend c w
  if ok == 0 then after ok w else
  let h := ld c F_LQH ok
  let t := ld c F_LQT h
  if h != t then
    let e := c + LQ + 16 * (h &&& 2047)
    let off := load64 e t
    let lf := load64 (e + 8) off
    let w := st c F_LQH (h + 1) lf
    let r := ld c F_RETX w
    let w := st c F_RETX (r + 1) r
    let w := sendChunk c off (lf &&& 0xffffffff) (lf >>> 63) w
    pump c (budget - 1) w
  else
    let off := ld c F_TXOFF t
    let endo := ld c F_TXEND off
    let fs := ld c F_FINSENT endo
    let md := ld c F_MAXDATA fs
    let msd := ld c F_MAXSD md
    let lim0 := if md < msd then md else msd
    let lim := if lim0 < endo then lim0 else endo
    if fs == 1 || (off >= lim && off < endo) then after msd w else
      let n0 := lim - off
      let n := if n0 > MSS then MSS else n0
      let fin : UInt64 := if off + n == endo then 1 else 0
      let w := sendChunk c off n fin msd
      let w := st c F_TXOFF (off + n) w
      let w := if fin == 1 then st c F_FINSENT 1 w else w
      pump c (budget - 1) w

/-- PTO expiry: retransmit whatever the current phase needs -/
def onTimeout (c w : UInt64) : UInt64 :=
  let stt := ld c F_STATE w
  let n := ld c F_PTON stt
  let w := st c F_PTON (n + 1) n
  if stt == 0 then sendCH c w
  else if stt == 1 then
    let f := c + TXF
    let p := ackFrame c 1 (after w f)
    let p := w8 p 1
    sendPkt c 1 f (p - f) p
  else
    let hd := ld c F_HSDONE w
    let w := if hd == 0 then
        let fl := ld c F_FLIGHTLEN hd
        let f := c + TXF
        let p := w8 (after fl f) 6
        let p := wv p 0
        let p := wv p fl
        let p := wcp p (c + FLIGHT) fl
        sendPkt c 1 f (p - f) p
      else w
    -- tail loss: everything in flight is presumed lost
    let fl := ld c F_FLOOR w
    let np := ld c (F_PN + 16) fl
    let rs := ld c F_RECOV np
    let w := st c F_RECOV np rs
    let w := detectLoss c fl np w
    let w := st c F_RECOV np w
    -- one PING so the peer acknowledges
    let f := c + TXF
    let p := w8 (after w f) 1
    let pn := sendPkt c 2 f 1 p
    after pn w

def ptoNs (c w : UInt64) : UInt64 :=
  let srtt := ld c F_SRTT w
  let n := ld c F_PTON srtt
  let base := if srtt == 0 then 300000000 else 2 * srtt + 20000000
  (base <<< (if n > 6 then 6 else n))

/-- application completion test by mode: 0 echo (stream rx FIN, all bytes), 1 uni send (FIN acked),
    2 upload with a reply (stream rx FIN) -/
def appDone (c w : UInt64) : UInt64 :=
  let m := ld c F_MODE w
  if m == 1 then ld c F_FINACKED m else
    let f := ld c F_SRXFIN m
    let g := ld c F_SRXCONTIG f
    if f != 0 && g + 1 == f then after g 1 else after g 0

def closeConn (c w : UInt64) : UInt64 :=
  let f := c + TXF
  let p := w8 (after w f) 0x1d
  let p := wv p 0
  let p := wv p 0
  sendPkt c 2 f (p - f) p

partial def drain (c w : UInt64) : UInt64 :=
  let fd := ld c F_FD w
  let n := Sys.recv fd (c + RXD) 65536 fd
  if Sys.isErr n || n == 0 then after n w else
    let d := ld c F_RXDG n
    let w := st c F_RXDG (d + 1) d
    let w := datagram c (c + RXD) (c + RXD + n) w
    drain c w

/-- event loop; returns 0 ok, 1 handshake failure, 2 peer close, 3 timeout -/
partial def loop (c w : UInt64) : UInt64 :=
  let stt := ld c F_STATE w
  let cl := ld c F_CLOSED stt
  if stt == 9 then after cl 1 else
  if cl == 1 then after cl 2 else
  let tn := now c cl
  let dl := ld c F_DEADLINE tn
  if tn > dl then after dl 3 else
  let dn := if stt == 2 then appDone c dl else after dl 0
  if dn == 1 then after (closeConn c dn) 0 else
  let pto := ld c F_PTO dn
  let ms := if pto > tn then (pto - tn) / 1000000 + 1 else 0
  let r := Sys.pollIn (ld c F_FD pto) (c + A_PFD) (if ms > 50 then 50 else ms) pto
  let w := if r > 0 && r < 0x8000000000000000 then drain c r else after r w
  let w := tlsInit c w
  let w := tlsHs c w
  let w := sendAck c 0 w
  let w := sendAck c 1 w
  let stt := ld c F_STATE w
  let w := if stt == 2 then
      let la := ld c F_LACKED stt
      let fl := ld c F_FLOOR la
      let w := if la > 3 && la - 3 > fl then detectLoss c fl (la - 3) fl else after fl w
      let mode := ld c F_MODE w
      let mu := ld c F_MAXUNI mode
      let ok := if mode == 1 then mu > 0 else true
      let w := if ok then pump c 64 mu else after mu w
      sendAck c 2 w
    else w
  -- PTO: rearm while something is outstanding
  let tn2 := now c w
  let inf := ld c F_INFLIGHT tn2
  let p0 := ld c F_PTO inf
  let pto := ptoNs c p0
  let w := if tn2 > p0 then
      let w := if stt != 2 || inf > 0 || (ld c F_HSDONE inf) == 0 then onTimeout c inf else after inf w
      let t3 := now c w
      st c F_PTO (t3 + ptoNs c t3) t3
    else after pto w
  loop c w

/-- connect to ip:port (ip = 4 network-order bytes at `ip`), ALPN at `alpn` ([len][bytes]),
    identity seed (32 B) at `seed`, send `n` bytes from `src` per `mode`. Returns the region. -/
def run (ip port alpn seed mode src n w : UInt64) : UInt64 :=
  let c := CU.mmap REGION w
  let w := Sys.sockaddr (c + A_SA) ip port c
  let fd := Sys.udpConnect (c + A_SA) w
  let w := Sys.setOpt fd 8 4194304 (c + A_TMP) fd    -- SO_RCVBUF
  let w := Sys.setOpt fd 7 4194304 (c + A_TMP) w     -- SO_SNDBUF
  let w := st c F_FD fd w
  let w := CU.copy (c + A_IP) ip 4 w
  let w := CU.copy (c + A_ALPN) alpn 256 w
  let w := CU.copy (c + A_SEED) seed 32 w
  let w := Ed.publicKey (c + A_SEED) (c + A_IDPK) w
  -- ed25519 SPKI prefix 30 2a 30 05 06 03 2b 65 70 03 21 00
  let w := store64 (c + A_SPKI) 0x652b030605302a30 w
  let w := store32 (c + A_SPKI + 8) 0x00210370 w
  let w := Sys.getrandom (c + A_DCID) 8 w
  let w := Sys.getrandom (c + A_SCID) 8 w
  let w := Sys.getrandom (c + A_XPRIV) 32 w
  let w := Sys.getrandom (c + A_RANDOM) 32 w
  let w := st c F_DCL 8 w
  let w := st c F_SCL 8 w
  let w := st c F_MODE (mode &&& 0xff) w
  let w := st c F_DBG (mode >>> 8) w
  let w := st c F_SID (if (mode &&& 0xff) == 1 then 2 else 0) w
  let w := st c F_TXSRC src w
  let w := st c F_TXEND n w
  let w := st c F_CWND 12000 w
  let w := st c F_SSTHRESH 0xffffffffffffffff w
  let w := X25519.publicKey (c + A_XPRIV) (c + A_XPUB) w
  let w := initialKeys (c + A_DCID) 8 (c + KS 0) (c + KS 0 + 0x500) (c + SC) w
  let w := buildCH c w
  let t0 := now c w
  let w := st c F_T0 t0 t0
  let w := st c F_DEADLINE (t0 + 20000000000) w
  let w := st c F_PTO (t0 + 300000000) w
  let w := sendCH c w
  let r := loop c w
  let w := st c F_ERR (ld c F_ERR r ||| (r <<< 32)) r
  after w c
def pr (k : String) (v w : UInt64) : UInt64 :=
  let w := writeStr 1 k w
  let w := PP.printU64 v w
  writeStr 1 "\n" w
end QC
