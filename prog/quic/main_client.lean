/-! `lsc-quic`: QUIC client driver. stdin: [ip 4 B, network order][port u16 LE][pad 2]
    [mode u64][n u64][identity seed 32][alpn: len u8 + bytes, 256 B][n data bytes]. -/
open LSC PP QC in
def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 67108864 w
  let n := CU.readAll inp 0 inp
  let port := load16 (inp + 4) n
  let mode := load64 (inp + 8) port
  let len := load64 (inp + 16) mode
  let m0 := CU.arenaMark len
  let c := QC.run inp port (inp + 56) (inp + 24) mode (inp + 312) len m0
  let m1 := CU.arenaMark c
  let err := ld c F_ERR m1
  let w := pr "result=" (err >>> 32) (after m1 err)
  let w := pr "arena_bytes=" (m1 - m0) w
  let w := pr "peer_close_code=" (err &&& 0xffffffff) w
  let t0 := ld c F_T0 w
  let ths := ld c F_THS t0
  let tdn := ld c F_TDONE ths
  let w := pr "handshake_us=" (if ths == 0 then 0 else (ths - t0) / 1000) tdn
  let w := pr "confirmed_us=" (if tdn == 0 then 0 else (tdn - t0) / 1000) w
  let tn := now c w
  let w := pr "total_us=" ((tn - t0) / 1000) tn
  let w := pr "state=" (ld c F_STATE w) w
  let w := pr "tx_datagrams=" (ld c F_TXDG w) w
  let w := pr "rx_datagrams=" (ld c F_RXDG w) w
  let w := pr "lost=" (ld c F_LOST w) w
  let w := pr "retransmits=" (ld c F_RETX w) w
  let w := pr "srtt_us=" ((ld c F_SRTT w) / 1000) w
  let w := pr "cwnd=" (ld c F_CWND w) w
  let w := pr "key_updates=" (ld c F_KU w) w
  let w := pr "acked_bytes=" (ld c F_ACKED_BYTES w) w
  let w := pr "stream_rx_bytes=" (ld c F_SRXCONTIG w) w
  let w := pr "client_cert_sent=" (ld c F_CERTREQ w) w
  let w := CU.printHex "server_pubkey=" (c + A_SPK) 32 w
  let w := CU.printHex "client_pubkey=" (c + A_IDPK) 32 w
  let g := ld c F_SRXCONTIG w
  let w := if mode == 0 then
      let eq := if g == len then memEq (c + SRX) (inp + 312) len g else after g 0
      pr "echo_match=" eq eq
    else
      CU.printHex "reply=" (c + SRX) (if g > 64 then 64 else g) g
  after w 0
