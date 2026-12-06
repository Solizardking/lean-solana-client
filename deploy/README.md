# Live gossip capture: where to run it and how

Goal (GOSSIP-LIVE-RUNBOOK.md): prove that mainnet-beta can *reach* the Lean
gossip client: inbound packet, gate Ping answered, PullResponse, verified
record. Everything here is read-only network participation with a
throwaway per-run identity. It touches no wallet and holds no secrets.


## New Fly org (8 Bit)

The live-test app in the new org is `musebook-gossip` (`deploy/fly/fly.toml`).
Its dedicated IPv4 is `149.248.200.130`. Set it with
`fly secrets set ADVERT_IP=149.248.200.130` (or uncomment it in fly.toml)
before a deploy. The 2026-11-28 app `lean-gossip` (org "dev", IP
`137.66.37.133`) is the old copy; leave it running until the new capture
proves reachability, then stop it and release that IP after approval.

Do not change `gossip.clawdcompute.us` until that proof is in and the cutover
is approved.


## What changed on 2026-12-05 and why the earlier runs could never pass

Mainnet runs Agave **v4.4.2** (`getVersion`, 2026-12-05). Reading that tag's
gossip source and Firedancer's parser turned up three defects in the v1
PullRequest. **Each one alone makes every pull get dropped before any Ping
is sent.** That explains `pkts=0` on the dev VM, Railway and Fly, whatever
the network:

| # | v1 behaviour | What Agave / Firedancer require | Fix (this PR) |
|---|---|---|---|
| 1 | Bloom `bits` written as `u64 words ‖ words` | bv `BitVec` = `Option<Box<[u64]>>` (u8 tag) ‖ words ‖ **u64 bit length** (wincode `bv.rs`, Firedancer `deser_bitvec_u64`). Without it the packet fails to deserialize | tag `1`, 22 words, len `1408` |
| 2 | `mask_bits = 0`, `mask = !0` | `CrdsFilter::sanitize` rejects `mask_bits < MIN_PULL_REQUEST_MASK_BITS` (= 6) | `mask_bits = 6`, rotating the 64 partitions `mask = idx<<58 \| !0>>6` |
| 3 | caller ContactInfo `shred_version = 0` | `check_pull_request_shred_version` drops the request unless it equals the cluster's (mainnet **50093**, devnet **7016** per the entrypoints' ip_echo) | `shred=N` (default per cluster); the capture script learns it from ip_echo |

The local loopback and peer tests could not catch these because both ends
used the same wrong layout. The vectors now check the PullRequest prefix
against an independent, field-by-field Python construction, and
`advertised_peer.py` parses the filter the way Agave does.

A fourth, host-side problem was confirmed on Fly on 11-28 (STUN): with the
socket bound to `0.0.0.0`, UDP left through Fly's regional NAT
(152.233.83.54), not the dedicated IPv4. **Fly's UDP docs require binding to
`fly-global-services`** so traffic goes out via the dedicated IP. The client
now takes `bind=A.B.C.D`, and the capture script passes the
`fly-global-services` address automatically on Fly. Fly documents this for
replies. Whether pulls *we* initiate also leave through the dedicated IP
stays unproven until the pre-flight STUN check in the evidence shows it.

## 2026-12-05 (later): the real cause, and Fly works

The Fly egress-NAT theory was wrong. Measured on `musebook-gossip`:

- STUN from a socket bound to `fly-global-services` maps to the dedicated IPv4 (149.248.200.130), same port; an unbound socket maps to the regional NAT. The capture already binds `fly-global-services`.
- A hand-signed Ping to the mainnet entrypoint gets a valid Pong back from both bound and unbound sockets, and from a NAT'd host (the box). Agave 4.4.2 pings the packet's *source* address (`check_pull_request` uses `request.addr`), so a NAT'd source is fine too.
- Cause 1 (client): `ContactInfo.version` was encoded as fixed u16 x3 + u8 client. `solana_version::Version` uses serde_varint for major/minor/patch/client. Three extra bytes shifted addrs/sockets/extensions, so Agave dropped every PullRequest before any Ping. A hand-built PullRequest with varint version bytes gets a Ping from the entrypoint; the old bytes get nothing. Fixed in `prog/gossip/wire.lean` (vector: 75 B ContactInfo with a 2-byte varint).
- Cause 2 (Fly only): the Fly UDP proxy rewrites the source port of datagrams reaching a service-port socket (Ping seen from 34.83.231.102:33386, not :8001). Agave accepts a Pong only from the address it pinged, so replying to the observed port left the gate closed. Reproduced with a Python client on `fly-global-services:8001`; replying to the entrypoint's gossip port 8001 fixes it, and `recvReady` now does that. (After the first redeploy with both fixes the capture still showed pongs == pkts for 7 minutes; after a machine restart it passed. Cause of that one bad run not determined.)

Result on Fly (dedicated IPv4, no Hetzner): all four milestones passed, `nodes=109 records=213 verified=213 pullresp=40` after 254 s. From a NAT'd host (egress != advertised): `nodes=65 records=122 verified=122` in 40 s. A Hetzner VPS is not required; Option A below stays valid as a 1:1-IP alternative.

## The capture script

`deploy/gossip_capture.py` (stdlib only) does the following:
- Pre-flight: ip_echo (TCP `entrypoint:8001`) to get the shred version and
  the address the cluster sees for us, plus a STUN check of UDP egress from
  the bound address. It warns when either differs from the advertised IP.
- Runs `./out/gossip <cluster> dur= ip= advert= shred= bind=` and tees stdout
  to `evidence/live/gossip-<utc>.log`.
- Writes `evidence/live/evidence-<utc>.json` with the command, host IDs (FLY_*),
  binary sha256, git commit, pre-flight, header and id lines, the
  first-seen UTC time and line for each milestone, the SUMMARY and the
  verdict (`passed_gate_end_to_end`). It rewrites the file on every
  milestone.

Useful flags: `--advert auto` (the address ip_echo reports; right on a
1:1-IP VPS), `--bind auto|none|A.B.C.D`, `--dur`, `--loop`, `--cluster devnet`.

## Option A: Hetzner Cloud VPS (recommended)

The public IPv4 is configured on the server's own interface, so traffic
leaves from the same address it arrives on. There's no NAT and no special
bind.

```bash
hcloud context create lean-gossip            # paste a Hetzner API token at the prompt
hcloud ssh-key create --name me --public-key-from-file ~/.ssh/id_ed25519.pub
hcloud server create --name lean-gossip --type cpx11 --location ash \
  --image debian-12 --ssh-key me --user-data-from-file deploy/hetzner/cloud-init.yaml
# about 10 min later (elan + lake build + tests):
ssh root@<ip> 'tail -3 /home/gossip/build.log; journalctl -u lean-gossip -n 30 --no-pager'
ssh root@<ip> 'cat /home/gossip/evidence/evidence-*.json'
hcloud server delete lean-gossip             # when done; billing is hourly
```

Cost: x86 shared vCPU plus a primary IPv4, about $5 to $8 a month, billed
hourly. A few hours of capture costs cents. The exact figure shows at
checkout. Pick whichever x86 type the location offers. Leave Cloud Firewall
off, or allow UDP 8001 inbound.

## Option B: Fly.io (the 11-28 path, now with the bind fix)

```bash
fly auth login                                       # or FLY_API_TOKEN from the vault
fly apps create lean-gossip                          # skip if the 11-28 app still exists
fly ips allocate-v4 -a lean-gossip                   # dedicated IPv4, $2/mo
fly secrets set ADVERT_IP=<that-ip> -a lean-gossip --stage
fly deploy . --config deploy/fly/fly.toml --build-arg GIT_COMMIT=$(git rev-parse HEAD) --ha=false
fly logs -a lean-gossip                              # [capture] MILESTONE ... lines
fly ssh console -a lean-gossip -C "sh -c 'cat /app/evidence/evidence-*.json'"
# stop paying when done:
fly scale count 0 -a lean-gossip && fly ips release <that-ip> -a lean-gossip
```

Cost: dedicated IPv4 **$2/mo** while it's allocated, plus a shared-cpu-1x
1 GB machine, about **$5 to $6 a month** if it runs around the clock
(prorated by the second). If the evidence's `preflight.stun.udp_egress` is
not the dedicated IP even with `bind=fly-global-services`, Fly can't pass
the gate. Use Option A.

**Check first:** the 11-28 deployment (app `lean-gossip`, machine
`84ee119fe4e218`, IPv4 137.66.37.133) was left RUNNING and may still be
billing.
