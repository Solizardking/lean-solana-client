# GOSSIP LIVE RUNBOOK — advertised-endpoint capture on Fly (mainnet)

Purpose: prove, against the **live mainnet-beta cluster**, that the Lean
gossip client can be *reached* — not just that it can pull. Agave's
`verify_gossip_addr` gate drops pull requests whose advertised gossip
address is unroutable and never sends its verification Ping; the
`advert=` mode exists to pass that gate. Local tests cannot prove live
reachability (see "Sandbox limit" below) — this runbook is the live proof
procedure.

## The binary

`./out/gossip`, rebuilt from source (`bash tests/run_gossip.sh`; the same
build also runs the wire vectors and the two-socket loopback). The copy
served by the demo dashboard is `demo/bin/gossip`; refresh it only via
`demo/bin/refresh.sh` + `demo/bin/SHA256SUMS` regeneration — never drop in
a prebuilt binary from elsewhere.

## Endpoint syntax

```
./out/gossip mainnet dur=<seconds> ip=<entrypoint-ip> advert=<public-ip>:8001
```

- `advert=A.B.C.D:PORT` — bind UDP `PORT` on all interfaces, sign
  `A.B.C.D:PORT` into the ContactInfo of every PullRequest, and serve
  pulls, inbound packets and Pong replies from that **one shared,
  unconnected socket**. Pong replies go to the Ping's real source
  address (that is what the gate checks).
- `ip=A.B.C.D` — the remote entrypoint override (unchanged meaning).
- Omitting `advert=` preserves the v1 connected-socket mode exactly.
- Malformed endpoints (`1.2.3:8001`, octet > 255, port 0 or > 65535,
  trailing junk) are rejected at startup with
  `Invalid advert endpoint; expected IPv4:port` and a non-zero exit.
- Dashboard equivalent: `DEMO_GOSSIP_ADVERTISE=<public-ip>:8001`
  (or `--gossip-advertise`) for `demo/server.py`'s supervisor.

## Fly posture (mainnet)

- Fly app with a **dedicated public IPv4** (UDP needs it; the shared
  anycast IPv6 path does not carry inbound UDP to the machine).
- Service: UDP **8001** → machine UDP 8001. The gossip entrypoints and
  peers speak on 8001; advertise exactly `<fly-public-ip>:8001`.
- Run: `./out/gossip mainnet dur=<window> ip=<a mainnet entrypoint ip> advert=<fly-public-ip>:8001`
  (omit `ip=` to use DNS resolution of entrypoint.mainnet-beta.solana.com).
- No secrets on the machine beyond the Fly deploy token used to launch
  it; the gossip identity key is generated per run and is not a wallet.

## The four capture milestones (in order)

1. **Inbound packet received** — `pkts=` in the status line goes above 0
   with packets that are not our own loopback traffic: a real peer (in
   practice the entrypoint's gate) found the advertised endpoint.
2. **Gate Ping answered** — `pongs=` increments: Agave's
   `verify_gossip_addr` Ping arrived at the advertised address and our
   Pong went back to its real source from the shared socket.
3. **PullResponse received** — `pullresp=` increments and `records=`
   grows: a peer accepted our signed PullRequest and answered with
   CRDS values.
4. **Record verified, fresh** — `verified=` increments and
   `lastverified_age=` reads `0s`/small: at least one received record's
   ed25519 signature verified through the repo's own `Ed.verify`, and
   the age shows it just happened.

A run that reaches milestone 4 has passed the gate end-to-end: reachable
advertised endpoint, gate Ping/Pong, pull answered, signature verified.

## Dashboard counter feed

Status line (every ~5 s and at exit as `SUMMARY`):

```
t=<s>s nodes=<n> records=<n> verified=<n> bad=<n> malformed=<n> pkts=<n> pongs=<n> pulls=<n> pullresp=<n> lastverified_age=<n>s|never
```

- `pkts` (state 64) inbound packets · `pongs` (72) · `pulls` (80) ·
  `verified` (40) signature-verified records · `pullresp` (328)
  PullResponses received · `lastverified_age` from state 336
  (lastVerifiedNs; `never` until the first verified record).
- `demo/server.py`'s `GOSSIP_STATUS_RE` consumes the prefix through
  `pulls=`; the appended `pullresp=`/`lastverified_age=` fields are
  dashboard-visible in the raw line (`last_line`) and parse-safe
  (verified against the regex 2026-11-28).

## Evidence to save from the Fly run

- The full client stdout (header line with `advertised=<ip>:8001`, all
  status lines, final `SUMMARY`).
- Fly app/machine identifiers and the allocated public IPv4.
- Timestamps (UTC) for each of the four milestones first being observed.
- The exact command line used (minus any tokens).

## Sandbox limit (why this runs on Fly, not here)

This VM's seccomp profile returns **EPERM for every unconnected UDP
`sendto`** — from the Lean client and from Python alike (the
`tests/run_gossip.sh` udp_probe prints `-1` for it). Connected UDP
sockets work, which is why the vectors and loopback pass locally.
Advertised mode *requires* unconnected send/receive on the shared
socket, so `tests/gossip/advertised_peer.py` can only complete its
validation stage here (5/5 malformed endpoints rejected; header, bind
and signed-ContactInfo path exercised) — its full Ping/Pong/PullResponse
exchange is expected to pass on an unrestricted host and is part of the
Fly run's job to demonstrate. Do not report the peer test as passed
until it has run green somewhere unconnected UDP actually flows.

## Update 2026-12-05: protocol fixes, bind=, capture tooling

- The v1 PullRequest was rejected by mainnet (Agave v4.4.2) before any Ping
  for three independent reasons: a missing BitVec Option tag and bit length
  in the bloom, `mask_bits=0` (the floor is 6), and `shred_version=0`
  (mainnet is 50093). All three are fixed. See deploy/README.md for sources.
- New flags: `shred=N` (default mainnet 50093 / devnet 7016) and
  `bind=A.B.C.D`. On Fly, bind the `fly-global-services` address, or UDP
  leaves via the regional NAT and the gate's Pong comes from the wrong IP.
  This is what sank the 11-28 run.
- `deploy/gossip_capture.py` runs the client, tees stdout and timestamps the
  four milestones into `evidence/live/evidence-<utc>.json`.
  `deploy/fly/` (fly.toml + from-source Dockerfile) and
  `deploy/hetzner/cloud-init.yaml` are the two launch paths.
- Sandbox note: the 2026-12-05 build box allows unconnected UDP `sendto`
  (the probe prints 8). `advertised_peer.py` passes there, with the new
  Agave-layout checks. The box sits behind a symmetric NAT (STUN shows a
  different public IP and port per socket), so live reachability still
  needs a 1:1 public-IP host.
