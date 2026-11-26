/-! `lsc-tpu`: build + sign a SOL transfer in Lean and send it over QUIC to a validator TPU
    (ALPN solana-tpu, ed25519 client certificate). stdin: the lsc-quic record (mode 1, n = 0)
    followed by [payer seed 32][to 32][recent blockhash 32][lamports u64]. -/
open LSC PP QC in
def lsc_main (w : UInt64) : UInt64 :=
  let inp := CU.mmap 1048576 w
  let n := CU.readAll inp 0 inp
  let port := load16 (inp + 4) n
  let a := inp + 312
  let lam := load64 (a + 96) port
  let tx := CU.mmap 65536 lam
  let txl := SolTx.transfer a (a + 32) (a + 64) lam tx (tx + 4096) tx
  let w := CU.printHex "tx_signature=" (tx + 1) 64 txl
  let w := pr "tx_len=" txl w
  let c := QC.run inp port (inp + 56) (inp + 24) 1 tx txl w
  let err := ld c F_ERR c
  let w := pr "result=" (err >>> 32) err
  let w := pr "peer_close_code=" (err &&& 0xffffffff) w
  let t0 := ld c F_T0 w
  let ths := ld c F_THS t0
  let tdn := ld c F_TDONE ths
  let w := pr "handshake_us=" (if ths == 0 then 0 else (ths - t0) / 1000) tdn
  let w := pr "confirmed_us=" (if tdn == 0 then 0 else (tdn - t0) / 1000) w
  let tn := now c w
  let w := pr "total_us=" ((tn - t0) / 1000) tn
  let w := pr "state=" (ld c F_STATE w) w
  let w := pr "client_cert_sent=" (ld c F_CERTREQ w) w
  let w := pr "max_streams_uni=" (ld c F_MAXUNI w) w
  let w := pr "fin_acked=" (ld c F_FINACKED w) w
  let w := pr "tx_datagrams=" (ld c F_TXDG w) w
  let w := pr "rx_datagrams=" (ld c F_RXDG w) w
  let w := CU.printHex "validator_tls_pubkey=" (c + A_SPK) 32 w
  let w := CU.printHex "client_identity=" (c + A_IDPK) 32 w
  after w 0
