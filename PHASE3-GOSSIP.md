# Phase 3 (first slice): a live gossip client in pure Lean

*Built and measured Nov 26, 2026 on the dev VM (Linux 6.12, seccomp-filtered
sandbox — see "Environment" below, it matters). Raw output is in
`evidence/gossip_local_proofs.txt`, `evidence/gossip_devnet_run.txt` and
`evidence/gossip_mainnet_run.txt`.*

Everything below is compiled by `lsc`: pure Lean plus the existing compiler
intrinsics. No C stubs, no `.s` files, no gcc in the output path. Networking
needed **no new compiler intrinsics**: the generic `syscall6` intrinsic
already covers socket (41), bind (49), connect (42), sendto (44), recvfrom
(45), poll (7), getsockname (51) and getrandom (318); the rest is Lean
wrappers in `prog/gossip/net.lean`.

## What shipped

| Piece | Where | Notes |
|---|---|---|
| UDP + DNS primitives | `prog/gossip/net.lean` | sockaddr_in codec, connected/unconnected send/recv, poll (single + array), getrandom, minimal DNS A query over UDP with compression-pointer parsing |
| Gossip wire codec | `prog/gossip/wire.lean` | bincode Protocol + CrdsValue/CrdsData: byte-exact sizers for LegacyContactInfo, Vote (incl. legacy tx), LowestSlot, LegacySnapshotHashes, AccountsHashes, EpochSlots, LegacyVersion, Version, NodeInstance, SnapshotHashes, ContactInfo; unimplemented variants (DuplicateShred, Restart*) fail the packet closed as malformed |
| The client | `prog/gossip/gossip.lean` | ephemeral ed25519 identity from getrandom (nothing persisted), signed PullRequests, every CrdsValue signature verified with the repo's own ed25519, Ping → Pong, distinct-node census from ContactInfo, status line every 5 s, bounded run (`dur=NN`, `mainnet`, `ip=A.B.C.D`, `loopback`) |
| Vectors | `tests/gossip/vectors.lean`, `tests/gossip/expected.lean` | hand-computed bytes constructed independently in `scripts/gen_gossip_expected.py` |
| Test runner | `tests/run_gossip.sh` | vectors + syscall probe + loopback |

## Wire-format facts worth writing down

From the Agave source (v2.0.14 serde and current master agree on every field
used here):

- Enums are u32 LE; `Vec` lengths are u64 LE — **except** short_vec fields
  (legacy transactions, ContactInfo's addrs/sockets/extensions), which are
  LEB128, and `serde_varint` fields (ContactInfo wallclock, SocketEntry
  port offset), also LEB128. ContactInfo is *not* plain fixint bincode.
- A CrdsValue signature signs exactly the serialized CrdsData bytes, against
  the `from` pubkey that starts every payload struct.
- A PullRequest bloom with **zero keys would vacuously "contain" every
  hash** on the receiver's side (the key loop never runs) and the sender
  would reply with nothing. The client sends 8 random keys and a zeroed
  1408-bit vector: `contains` is false for every hash, i.e. "send me
  everything", with mask = !0 / mask_bits = 0.
- Pong hash is **not** plain SHA-256(token): it is
  SHA-256(`"SOLANA_PING_PONG"` ‖ token), and the Pong signature signs those
  32 hash bytes. (The task brief said "SHA-256 of token"; the Agave
  `ping_pong.rs` prefix is authoritative and is what the client implements.)

## Correctness anchors (all in `evidence/gossip_local_proofs.txt`)

| Test | Result |
|---|---|
| `ci-bytes` — encoder vs hand-computed ContactInfo (77 B, two independent constructions) | PASS |
| `ci-decode` — hand-computed bytes parse through the packet path (records=1, bad=1 for zero sig, malformed=0) | PASS |
| `ci-verify` — self-signed ContactInfo verifies; gossip addr 1.2.3.4:8001 extracted | PASS |
| `pull-layout` — PullRequest is exactly 421 B with the expected bytes at every checked offset; self-processed: verified=1 | PASS |
| `rfc8032` — RFC 8032 TEST 1 verifies through the client's `Ed.verify` path; 1-bit tamper rejected | PASS |
| `pong-hash` — SHA-256(prefix ‖ 0³²) matches an independent hashlib digest | PASS |
| Loopback exchange (two bound + connected sockets, real kernel UDP): signed PullRequest → B, signed PullResponse → A, Ping → verified Pong | **PASS**: nodes=2 records=2 verified=2 bad=0 malformed=0 pkts=3 pongs=1, 34 ms |

## Environment: why the live runs show zero packets (measured, not guessed)

This sandbox filters syscalls (seccomp, mode 2). Measured with the raw
probe (`tests/gossip/probe.lean`, output in the proofs file) and confirmed
from Python:

- `socket()` / `bind()` / `poll()` work.
- `sendto` / `sendmsg` **with a destination address return −1 (EPERM)** —
  even to 127.0.0.1. `connect()` + `sendto` with a NULL destination is
  allowed, so the client uses one connected socket per peer (pool of 8).
  On an unrestricted host the same code path is valid; an unconnected
  socket would additionally receive pushes, which a connected pool cannot.
- Connected sends to the Internet leave (no error), but **no UDP reply
  ever comes back** (the VM's egress is a TCP proxy; a connected DNS query
  to 1.1.1.1 times out from both Python and the client). DNS therefore
  fails over to fallback entrypoint constants resolved out-of-band on
  2026-11-26 via DNS-over-HTTPS: devnet `entrypoint.devnet.solana.com`
  → 35.197.53.105, mainnet-beta `entrypoint.mainnet-beta.solana.com`
  → 34.83.231.102, both gossip port 8001.

Live attempts (full logs in `evidence/`): devnet 45 s and mainnet-beta
45 s each sent **15 signed PullRequests** (send path works, `pulls=15`)
and received **0 packets** (`pkts=0`, all counters 0). That is the
sandbox's UDP return path, documented from real attempts — on a host with
working UDP the same binary is expected to fill the node table; that
remains **unproven** until run on such a host.

## Compiler quirks found on the way

- A pure `let` that references an older value, placed *after* a
  token-producing `if` expression, can confuse the effect checker
  ("does not consume the latest effect's result" at the next effect).
  Computing the pure value *before* the `if` avoids it (see
  `resolveEntrypoint`).
- `rec` is a reserved word; don't name a counter that.

## What's left

- **Live verification on an unrestricted host** (the headline run:
  records verified against real devnet/mainnet traffic, bad=0).
- PushMessage-driven peer discovery is parsed and verified, but pull
  targets beyond the entrypoint only come from ContactInfo gossip
  addresses — with no inbound traffic in this sandbox the pool never
  grows past the entrypoint here.
- PruneMessage is counted, not parsed; DuplicateShred and Restart*
  CrdsData variants fail closed.
- **P2 (QUIC + TLS 1.3 transaction submit) landed upstream in parallel**
  with this work (QUIC v1 client + TLS 1.3 handshake in pure Lean, TPU
  transfer landing on a local agave validator — see PHASE2.md), so the
  submit leg is no longer outstanding. What the two halves do not yet do
  together: submit *through* gossip-discovered leaders — the gossip peer
  table and the QUIC TPU client are separate programs today.
- Shreds / erasure coding (rest of P3) not started.
