# Phase 2: QUIC + TLS 1.3 in pure Lean, and a transaction to a TPU

*Measured Nov 26, 2026 on the same 8-vCPU shared Xeon VM as P1 (Linux 6.12, AES-NI, PCLMULQDQ, AVX2). Everything runs on loopback. Raw output is in `evidence/p2/`.*

Every byte of QUIC, TLS and crypto in the client is Lean compiled by `lsc`: no C, no asm, no libc, no OpenSSL. UDP goes through raw `socket`/`connect`/`sendto`/`recvfrom`/`poll` syscalls (`prog/net/sys.lean`), and AES-NI and PCLMULQDQ are compiler intrinsics. The servers (aioquic, quinn, agave) and the Python libraries (pyca/cryptography, hashlib, PyNaCl) are **interop peers and test oracles only**. Nothing links them.

## Status
| # | Unit | Result | Commit |
|---|---|---|---|
| 1 | AES-NI/PCLMUL intrinsics; AES-128, AES-128-GCM, HMAC-SHA256, HKDF, HKDF-Expand-Label, X25519 | NIST/McGrew–Viega GCM, FIPS-197 C.1, RFC 4231, RFC 5869, RFC 7748 (§5.2 incl. 1,000 iterations, §6.1) and 210 random oracle checks pass in all 3 compiler modes | `16c92da` |
| 2 | QUIC v1 varints, Initial secrets, packet and header protection, PN decoding | **RFC 9001 Appendix A.1–A.3 byte-exact** (vectors extracted from the RFC text by the test), tampering rejected, all 3 modes | `602df84` |
| 3 | TLS 1.3 client handshake + QUIC client | handshake and echo against **aioquic 1.9.2**; 10 MB upload | `cdb4b50` |
| 4 | 1-RTT key update, Solana TPU client | 50 MB upload to **quinn** (its server rotates keys mid-transfer); a SOL transfer built and signed in Lean lands on a local **agave** `solana-test-validator` via TPU QUIC (measured on **4.3.1**; **mainnet is Agave 4.4.2** as of Dec 2026) | `fc3f20a` |
| 5 | Hardening | fuzzing found and fixed out-of-bounds lengths (STREAM/CRYPTO past the packet end, unbounded ACK spans): 3 × 16,000 cases, no crash or hang | `7623448` |
| 6 | Strict ed25519 | `Ed.verifyStrict` rejects small-order A/R (the `verify_strict` rules Solana uses) and is used for TLS CertificateVerify | `0d5f9c0` |

## What works, end to end
- **TLS 1.3** (RFC 8446) for QUIC (RFC 9001): `TLS_AES_128_GCM_SHA256`, X25519, ed25519 (`0x0807`). The client builds the ClientHello with SNI, ALPN and QUIC transport parameters, then handles ServerHello, the full key schedule, EncryptedExtensions (transport parameters parsed), CertificateRequest, Certificate (end-entity SPKI key extracted), CertificateVerify (strict ed25519 over the transcript), and Finished (HMAC checked). Its own flight is an optional client Certificate and CertificateVerify, then Finished.
- **QUIC v1** (RFC 9000):
  - Initial, Handshake and 1-RTT packet spaces; long and short headers; coalesced packets; Initial padding to 1,200 B.
  - Header protection and AEAD (RFC 9001 §5), plus 1-RTT **key update** (§6).
  - CRYPTO and STREAM reassembly with out-of-order data; ACK frames with ranges (generated from a per-space bitmap and parsed with ECN). The full frame set is parsed: MAX_DATA/MAX_STREAM_DATA/MAX_STREAMS, NEW_CONNECTION_ID, HANDSHAKE_DONE, CONNECTION_CLOSE and more.
  - Connection and stream flow control is respected.
- **Loss and congestion** (RFC 9002, minimal): a 1-RTT sent-packet table, packet-threshold loss (3), a retransmit queue, NewReno slow start and congestion avoidance with one halving per recovery period, an RTT EWMA, and PTO with exponential backoff (re-arms on ACK progress). Handshake-phase PTO re-sends the ClientHello or the client flight.
- **Solana TPU** (`prog/solana/`):
  - ALPN `solana-tpu`.
  - The client certificate uses agave's minimal ed25519 X.509 layout, re-encoded by `scripts/gen_cert.py` and bound to the client identity. TLS CertificateVerify is signed with that identity.
  - The client waits for the server's MAX_STREAMS before opening a unidirectional stream, sends one 215-byte legacy transfer transaction (built and signed by the Lean ed25519), then closes once its FIN is acked.
  - The validator's TLS key matched its identity (`BoRoVAQ8…`). Payload sends: 10/10 transactions landed (`err=None`, confirmed) and the recipient's balance changed by exactly the transferred lamports (`evidence/p2/tpu_run.txt`).

## Tests (all pass; `evidence/p2/tests_crypto_quic.txt`, `evidence/p2/interop.txt`)
- `tests/run_p2_crypto.sh`: AES-128-GCM (5 spec vectors and 75 random, each sealed, opened and rejected when tampered in the tag, ciphertext and AAD), and HMAC/HKDF/X25519 (150 checked lines). All run in default, `--no-ra` and `--no-inline` modes.
- `tests/run_quic.sh`: RFC 9001 A.1–A.3 in 3 modes. It checks the Initial secrets, key, iv and hp; the client Initial protected byte-for-byte (1,200 B); the server Initial protected and unprotected; and that a tampered packet fails.
- `tests/run_ed25519.sh` adds strict verify. The identity-point forgery (A = R = O, S = 0) is **accepted by plain cofactorless RFC 8032 verify** and rejected by `verifyStrict`. Small-order R is rejected, and 20 honest signatures pass both.
- `tests/run_quic_interop.sh`:
  - Fuzz: 3 seeds × 16,000 random and structure-aware frames and datagrams.
  - aioquic echo at 0, 1, 1,200, 5,000 and 100,000 B, checking that the CertificateVerify key equals the server cert key.
  - aioquic 10 MB upload (the server's byte count is checked).
  - quinn-perf 20 MB upload (with a key update).
  - Local TPU: the transaction must land.

## Numbers (`scripts/bench_p2.py` → `evidence/p2/bench.{txt,json}`, medians)
| Metric | lsc | Reference, same session |
|---|---|---|
| AES-128-GCM seal, 1,200 B packets | **438 MB/s** | openssl 3.5: 5,778 MB/s (13×) |
| X25519 | **4,739 /s** | openssl 3.5: 35,050 /s (7.4×) |
| HKDF-Expand-Label | **368k /s** | — |
| Handshake, client start → complete (aioquic server) | **5.1 ms** | aioquic client: 6.8 ms |
| Handshake (quinn server) | **3.7 ms** | aioquic client: 5.5 ms |
| Handshake with client cert (agave TPU) | **4.4 ms** | aioquic client: 5.2 ms |
| Upload, one stream → quinn server | **178 MB/s** (1.4 Gbit/s) | quinn-perf client: 1,393 MB/s (7.8×); aioquic: 26 MB/s |
| Upload → aioquic server (Python-bound) | 21 MB/s | aioquic client: 20 MB/s |
| Transfers landed on local agave TPU | **10/10** | |
| Arena per connection | 1.53 MB, all from handshake crypto; the data path allocates ~0 B (50 MB upload: +1 KB) | |

![P2](visuals/p2-quic.png)

**Reading the numbers.**
- Handshakes beat aioquic, but that is a Python client: the comparison mostly shows our handshake isn't the slow part. There is no Rust-client handshake latency here, because quinn-perf doesn't report one; that's a gap in the measurements.
- Bulk throughput is **7.8× behind quinn**, which uses GSO/sendmmsg and batch crypto.
- lsc sends one packet per `sendto`. GHASH reduction runs in scalar code after 4 PCLMULs per block, with no aggregated reduction, no AVX2/VAES and no pipelining.
- Throughput to the aioquic server is bounded by Python on both sides.

## Design notes
- **AES without tables.** The key schedule's SubWord runs as AESENCLAST on a broadcast word: ShiftRows is the identity when all 4 columns are equal. There are no secret-indexed loads anywhere in AES or GHASH.
- **GHASH:** blocks are read big-endian, multiplied with 4 × VPCLMULQDQ, the 255-bit product is shifted left by 1, and the result is reduced mod x^128 + x^7 + x^2 + x + 1 with 64-bit shifts and xors.
- **State is raw memory.** A connection is a single 12 MB mmap with fixed offsets (`prog/quic/client.lean` header). The cursor-style writers (`w8`, `w16`, `wv`, …) return the advanced pointer, which doubles as the effect token, so the effect checker orders every store.
- **Not validated, by design (Solana style):** the server certificate chain, like agave's `SkipServerVerification`. The CertificateVerify signature over the transcript is still checked strictly, so the peer must hold the certificate's key.

## Where P2 stops (honest scope)
- **One connection and one stream per run.** There's no 0-RTT, session resumption, Retry, version negotiation, connection migration, PATH_CHALLENGE response, NEW_CONNECTION_ID use, ChaCha20-Poly1305, P-256 or RSA certificates, and no HelloRetryRequest (we only offer x25519, which every Solana peer accepts).
- **Loss recovery is minimal:**
  - no time-threshold loss and no pacing;
  - ACKs for Initial and Handshake packets aren't tracked; the PTO re-sends the whole flight;
  - the congestion window grows without bound when there is no loss.
- **Only tested locally:** loopback only, never against a remote, testnet or mainnet TPU. There's no leader schedule or stake-weighted QoS logic.
- **Memory:** the arena still has no free. One connection costs 1.5 MB of handshake crypto temporaries. A long-running sender that opens many connections needs per-connection `arenaMark`/`arenaReset` (sound, because connection state lives in mmap) or, better, the Lean IR RC (`docs/COMPETITIVE.md` A1). The steady-state data path doesn't allocate.
- **No proofs yet** about the parsers (in-bounds reads, varint round-trip). The assurance comes from RFC vectors, interop and fuzzing.
- **Not audited, and not constant-time-certified** (see `SECURITY.md`).

## Reproduce
```sh
lake build
./tests/run_p2_crypto.sh && ./tests/run_quic.sh && ./tests/run_ed25519.sh
pip install --user aioquic          # interop peer / oracle only
./tests/run_quic_interop.sh         # optional: QUINN_PERF=…/quinn-perf, local solana-test-validator on :18899
solana-test-validator --reset --rpc-port 18899 --gossip-port 18000 --dynamic-port-range 18001-18100 &
python3 scripts/tpu_send.py         # Lean builds+signs a transfer and sends it to the LOCAL TPU (refuses non-loopback)
python3 scripts/bench_p2.py && python3 scripts/visuals/p2_quic.py
```

## Credits
- [MidTermDev/lean-Solana-client](https://github.com/MidTermDev/lean-Solana-client) (MIT) served as the architecture guide for this phase:
  - its `lib/Sys.lean` (typed raw-syscall socket layer) motivated `prog/net/sys.lean`;
  - its wire-parser fuzz test motivated `tests/quic/fuzz_frames.lean`;
  - its layered `lib/` structure (Sys / Crypto / Solana) is the model for `prog/net`, `prog/quic` and `prog/solana`.
  
  No code was copied (our compiler, frontend and code style differ). It has no QUIC/TLS/TPU; see the gap table in the README.
- The client certificate layout follows agave's `solana-tls-utils` (`new_dummy_x509_certificate`, Apache-2.0). The DER bytes were re-encoded; no agave code is included.
- RFC 9000/9001/9002/8446/7748/5869/4231, NIST SP 800-38D and FIPS 197 were used for vectors and algorithms.

**Nov 27, 2026 note:** AES-GCM gained a VAES two-block CTR path with runtime
CPUID dispatch (GHASH unchanged, still 128-bit serial). On the contended EPYC 9D25
build VM it measured 207 MB/s vs 178 MB/s with dispatch forced off (1,200 B
packets, interleaved medians; openssl read 2,670 MB/s in the same conditions vs
5,778 MB/s in the quiet session above). See PHASE1.md's SIMD section and
`evidence/simd/`.
