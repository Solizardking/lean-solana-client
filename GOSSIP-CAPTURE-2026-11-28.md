# GOSSIP CAPTURE — 2026-11-28 (Fly, mainnet)

Status: **LIVE ON FLY — capture running; pre-flight GREEN; cluster milestones
1–4 not yet hit (entrypoint has not pinged or answered as of last read).**
Machine left RUNNING. Last read: 2026-11-28T19:54:33Z.

## Deployment (live)

- App: `lean-gossip` (org: personal / "dev"), region **iad**
- Machine: `84ee119fe4e218` ("divine-smoke-3190"), state **started**
  (a second HA machine from the first deploy was deleted; exactly one runs)
- Dedicated public IPv4: **137.66.37.133** (Fly dedicated ingress, **$2/mo**)
- Service: UDP 8001 → machine UDP 8001; advertise `137.66.37.133:8001`
- Machine size: shared-cpu-1x, memory raised 256MB → **1024MB** mid-session
  (see "Run history" — a run died with exit 137/SIGKILL at 256MB; OOM
  suspected, not proven; machine total at 1GB ≈ $5–6/mo if run continuously)
- Image: `registry.fly.io/lean-gossip:deployment-01M8HSZ7VPACEAPT5A3WYD86XW`
  (39 MB, remote-built from the staged package)
- Binary: lean-solana-client @ d140439, `demo/bin/gossip`
  sha256 20f8c807ba18526a6b1ecca912e6dc34676dfd1c633f84cab1127e4eca15b878
- Entrypoint peer: 34.83.231.102:8001 — verified via Cloudflare DoH as the
  current (only) A record for entrypoint.mainnet-beta.solana.com; the binary
  used its compiled-in fallback constant because DNS resolution failed
  inside the machine (same IP either way).

## Auth — how it was solved (no token values anywhere)

- The chat-pasted FlyV1 token string was retrieved character-complete and
  hash-verified against the stored message (md5 match, 651 chars — the
  string was NEVER truncated). It authenticated at first:
  `flyctl auth whoami`, `apps list`, `apps create`, and the first `deploy`
  all succeeded (~14:2x–14:3x EST), matching the dev's report that the same
  token deployed leveraged-prediction.
- flyctl v0.5.19's clients behave inconsistently with this token type:
  its flaps/machines **read** paths present the root macaroon without the
  third-party discharge ("missing third-party discharge token"), while its
  deploy path and — under `FLY_ACCESS_TOKEN` instead of `FLY_API_TOKEN` —
  the IP-allocation path present it correctly.
- The pasted token then **expired mid-session**: by ~15:0x EST every call
  with it failed, including `auth whoami`. (Its discharge segment appears
  to be short-lived.)
- The **Secure Vault copy (connector `custom.flyio`) works for everything**
  and is a different, longer-lived token. All later operations (Machines
  list/get/update/restart/exec, GraphQL setSecrets) were done through the
  surrogate exchange: requests carry an `hsurr:` surrogate that is swapped
  for the vault credential on egress to api.fly.io / api.machines.dev.
  **Future Fly work should use the vault connector, not a chat paste.**
- Operational substitutions forced by the above: ADVERT_IP was delivered
  via the machine config env (Machines API update) after `fly secrets set`
  staged it without a release (release: null; a plain restart did not pick
  it up). fly.toml's [env] also carries ADVERT_IP with an explanatory note
  so future deploys keep it.

## Pre-flight on Fly — GREEN (twice)

`tests/gossip/advertised_peer.py` on the Fly machine:

```
--- advertised_peer.py pre-flight ---
PASS advertised endpoint, signed gate Ping/Pong and verified PullResponse
--- pre-flight exit: 0 ---
```

First pass at entrypoint start 2026-11-28T19:36:19Z; passed again on the
post-memory-bump boot (run start 19:50:08Z). This is the full exchange that
this build VM's seccomp makes impossible locally.

## Run history (machine log /app/logs/gossip.log)

- Run 1: start 19:36:23Z, advert=137.66.37.133:8001, id f349847b…
  **exit 137 (SIGKILL) at 19:47:40Z** after ~11.3 min / 174 pulls.
- Run 2: start 19:47:42Z (entrypoint loop restart), superseded by the
  1GB config update.
- Run 3: start 19:50:08Z after the memory bump; alive at last read
  (t=260s, pulls=87, all other counters 0).

## Milestones (live mainnet cluster)

1. **Inbound packet (pkts > 0): PARTIAL / infrastructure-proven only.**
   Run 1 recorded pkts=1 (malformed=1) at t≈260s (~19:40:43Z) — that packet
   was an external junk probe sent from the build VM to
   137.66.37.133:8001, i.e. **Fly's inbound UDP path to the machine is
   proven**, but no real gossip peer packet has arrived yet.
2. **Gate Ping answered (pongs > 0): NOT YET** (pongs=0 in all live runs;
   the pre-flight's scripted gate exchange passed, which is a different
   thing).
3. **PullResponse received (pullresp > 0): NOT YET** (pullresp=0,
   records=0; pulls sent: 174 in run 1, still climbing in run 3).
4. **Record verified fresh (verified ≥ 1): NOT YET** (verified=0,
   lastverified_age=never).

Open hypotheses for the entrypoint's silence, in order of suspicion:
(a) a pull-only client never appears in the entrypoint's CRDS (no Push),
so its pull requests are ignored — a protocol finding about the v1 client,
not an infra failure; (b) Fly egress UDP leaves via a NAT address ≠ the
advertised ingress IPv4, which may fail Agave's address-verification
expectations even with advert= mode; (c) entrypoint engagement is simply
slower than the ~15 min observed so far. The run loop continues in 1-hour
windows; re-read the log later to see if 2–4 land.
**Update (~20:0xZ): hypothesis (b) is CONFIRMED by STUN probe — see
"Egress-IP test" below.**

## Egress-IP test — 2026-11-28 ~20:0xZ (dev-approved)

Question: does UDP leaving the machine carry the advertised dedicated
ingress IP (137.66.37.133) as its source, or a different NAT address?
Method: exec into the running machine (Machines API via the vault
surrogate; machine NOT stopped/restarted), run RFC 5389 STUN Binding
requests from inside to four independent STUN servers (Google
74.125.250.129:19302, Cloudflare 162.159.207.0:3478, Twilio
54.172.60.78:3478, Nextcloud 46.225.95.169:3478 — IPs pre-resolved via
DoH; server IPs hardcoded because in-machine DNS is unreliable), from
several local source ports; parse XOR-MAPPED-ADDRESS. TCP egress read
from api.ipify.org + ifconfig.me for contrast.

Raw results:

- Local port 8001: bind FAILED, EADDRINUSE, with and without
  SO_REUSEADDR — the running gossip process holds 8001 exclusively, so
  the gossip socket itself could not be probed directly; the ports
  below characterize the same NAT path.
- Local port 57786 (ephemeral): all 4 servers report
  **152.233.83.54:57786**.
- Local port 40001: all 4 servers report **152.233.83.54:40001**.
- Local port 51234: all 4 servers report **152.233.83.54:51234**.
- TCP egress: **152.233.83.54** (both echo services agree).

**VERDICT: hypothesis (b) CONFIRMED — egress ≠ advertised ingress.**
UDP (and TCP) leaving the machine is NAT'd to **152.233.83.54**, Fly's
regional egress address — not the dedicated ingress 137.66.37.133 that
the client advertises. The mapping is otherwise clean: the source port
is preserved 1:1 and identical across all four destinations (endpoint-
independent mapping). But any peer that checks a packet's source
against the advertised contact address — Agave's verify_gossip_addr
expectations — sees 152.233.83.54:8001 where 137.66.37.133:8001 was
advertised, and replies/pings aimed at the egress address have no
dedicated inbound route (152.233.83.54 is a shared regional NAT
address, not allocated to this app). As configured on Fly, the cluster
cannot verify or call back this endpoint, which fully explains the
entrypoint's silence (pulls climb — 317 by t=952s in the current run —
while pkts/pongs/pullresp/verified stay 0). Hypothesis (a) (pull-only
client never enters CRDS) may also be true, but it is no longer needed
to explain the silence, and it cannot be isolated until the address
mismatch is removed.

Options (analysis only — none implemented):
1. Advertise the egress address — not viable: 152.233.83.54 is shared,
   not allocated to this app, can change, and has no unsolicited
   inbound route to the machine.
2. Check whether Fly offers a pinnable static egress IP that can be
   made identical to an ingress allocation — historically Fly
   dedicated IPs are ingress-only and egress is regional NAT; would
   need Fly confirmation.
3. Move the capture to a host class with a true 1:1 routed public IPv4
   (typical VPS / dedicated server), where the interface address IS
   the public address and egress == ingress by construction.
4. Keep Fly for compute but tunnel UDP through a 1:1-IP host
   (e.g. WireGuard) so both directions use that host's address.

Machine left RUNNING, capture loop intact (verified after the test:
state `started`, log advancing, pulls climbing).

## Move off Fly — host inventory (2026-11-28 ~20:1xZ)

Dev's call: move the capture to a host with a true 1:1 public IPv4.
Phase 1 inventoried every already-connected host class before any new
spend. Verdict: **nothing already-paid qualifies; stopped before
spending.** Fly machine left RUNNING (no verified replacement yet);
DNS gossip.clawdcompute.us unchanged (→ 137.66.37.133).

- **Smol Machines (custom.legacy-smolmachines) — DOES NOT QUALIFY.**
  (1) The stored API key is EXPIRED: `GET /v1/machines` → HTTP 401
  `{"code":"expired_key","retryable":false}` (the request carried the
  credential; the key itself is dead). Machines could not even be
  listed; the dev would have to mint a fresh Smol API key first.
  (2) The persistent clawd-box machine (mach-f5106bbdf52f49c1afa1777f6250e6b3)
  carries a live workload and was not touched. (3) Networking model,
  from Smol's own docs: published ports are host:guest mappings,
  public ingress runs through platform URLs / port-links, egress is
  mediated by a host-side gateway (allow lists "enforced by the
  host-side gateway"; gateway 100.96.0.1, a CGNAT-range address), and
  the default backend gives the guest no visible network interface.
  No dedicated public IPv4 assigned to the guest exists in their
  model — it is NAT + port publishing, the same shape as Fly.
- **RunPod (custom.runpod) — DOES NOT QUALIFY (twice over).**
  Account read via GraphQL: `clientBalance: 0`, pods: [] — any pod
  (including a GitHub-repo deploy; the dev linked GitHub on
  2026-11-28) bills against this balance and RunPod requires prepaid
  credit, so no pod can start without the dev adding funds = new
  spend. Decisive on networking regardless: RunPod's own docs
  (pods/configuration/expose-ports, updated 2026-01-14) offer exactly
  two exposures — HTTP proxy and TCP forwarding with a *mapped*
  external port — and their migration doc states flatly: "UDP port
  mapping — No equivalent. Pods don't support UDP." Gossip is
  UDP-only: there is no public UDP endpoint to advertise, so the
  egress==advertised-endpoint test cannot even be constructed. The
  GitHub connection changes how code lands on a pod, not the network
  model. (The GitHub deploy flow is also a RunPod-console/browser
  operation.)
- **Other connected host classes — none qualifies (brief check of the
  connector inventory).** Phala Cloud: TEE CVMs sit behind the dstack
  ingress gateway (domain-based; no raw 1:1 IPv4 + UDP). Railway /
  Render / Vercel: PaaS domain/proxy ingress, no raw 1:1 UDP. E2B:
  sandbox API, no public 1:1 UDP endpoint. HF Inference Endpoints:
  managed inference only. Tailscale: tailnet addresses are 100.x
  CGNAT — private by design, unreachable from arbitrary internet
  peers.

**Recommendation (awaiting the dev's single action): Hetzner Cloud
CX23 in Ashburn, Virginia (location `ash`).** 2 shared vCPU
(Intel/AMD x86 — matches the shipped x86-64 binary; the ARM CAX11
would need a rebuild), 4 GB RAM, 40 GB NVMe. Price: €5.49/mo excl.
VAT on Hetzner's official price list since the 2026-06-15 adjustment,
+ €0.50/mo Primary IPv4 = €5.99/mo (US locations bill in USD,
≈ $6.68/mo per a Nov 2026 read of Hetzner's price page; exact figure
shows at checkout). Why the IP is truly 1:1, from Hetzner's own docs:
the Primary IPv4 is configured on the server's own network interface
("By default, cloud servers obtain their Primary IPv4 address via
DHCP"; their static-IP doc shows the public address as a /32 on eth0
via gateway 172.31.1.1) and a Primary IP can be assigned to at most
one server — there is no NAT translation layer, so egress source ==
interface address == the address peers see, and inbound routes
straight to it. Cloud Firewalls are opt-in (none attached = no
filtering); if one is attached, allow UDP 8001 inbound. Dev's single
action: create the Hetzner Cloud account + add a payment method,
then put a Hetzner Cloud API token in the Secure Vault — deployment,
peer test, STUN check, DNS repoint and Fly stop then proceed exactly
as the Fly run did.

## How to read the capture from here

Machine exec via the vault surrogate (see any custom connector helper for
the pattern), e.g. POST
`https://api.machines.dev/v1/apps/lean-gossip/machines/84ee119fe4e218/exec`
with `{"command":["sh","-c","tail -20 /app/logs/gossip.log"]}`.
Do NOT rely on the chat-pasted token — it is expired.

## Dashboard

Not wired: the /lean dashboard supervises a local binary. The Fly log's
status lines are parse-compatible with demo/server.py's GOSSIP_STATUS_RE;
pointing the dashboard at this log stream is a follow-up.
