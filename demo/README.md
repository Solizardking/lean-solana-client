# Live demo

`server.py` (stdlib only) runs the real lsc-compiled static binaries next to
C / openssl / libsodium baselines and streams every batch to the browser over
Server-Sent Events. Nothing on the page is hardcoded: every value is parsed
from a line a process printed during the current session.

```bash
./demo/run.sh            # local: http://127.0.0.1:8787/
docker build -f demo/Dockerfile .   # cloud image (Railway): prebuilt ELFs from demo/bin/
```

## Lanes

- **ring lane** — futex ping-pong + streaming, lsc vs gcc -O2 C (see the page
  caveats for the cached-index story).
- **crypto lane** — SHA-256 (scalar, AVX2 8-way and SHA-NI rows side by side), SHA-512, ed25519 verify/sign, lsc vs openssl/libsodium. The page header shows the SIMD feature set probed from the real lsc binary at runtime (CPUID + XCR0), not hardcoded text.
- **gossip lane** — the Phase-3 gossip client (`prog/gossip/gossip.lean`,
  shipped prebuilt as `demo/bin/gossip`) run as a long-lived child against
  **mainnet**: ephemeral ed25519 identity, signed PullRequests, every inbound
  record's signature verified with the repo's own ed25519. The supervisor in
  `server.py` only parses the binary's own status lines
  (`t=Ns nodes=… records=… verified=… bad=… malformed=… pkts=… pongs=… pulls=…`)
  and republishes them over SSE (`type: "gossip"`, also at `/api/gossip`).
  Counters are never synthesized server-side.

### Which host runs the gossip binary, and why

The gossip binary runs **inside the demo container itself** (Railway), next
to `server.py` — the demo host is the first non-sandbox host this project
controls, and the whole point of the lane is to find out whether its network
returns inbound UDP. Before each run the supervisor resolves the cluster
entrypoint's current A record over HTTPS (DNS-over-HTTPS, the one lookup
that works even where UDP DNS does not) and passes it as `ip=`; if that
fails the binary falls back to its own DNS, then to its compiled-in fallback
constant, and says which source won on its own status output.

Outcomes are reported honestly, by the binary's counters:

- `pkts > 0` → status **live**: PullResponses are arriving and being verified.
- pulls climbing, `pkts = 0` after 20 s → status **no-inbound**: no gossip
  packets are coming back. The supervisor's UDP DNS control probe
  (1.1.1.1:53, published in the same snapshot) separates the two causes that
  look identical in the counters: a host whose UDP return path is dead (the
  dev sandbox — probe gets nothing) vs. Agave's reachability gate (Railway —
  probe replies in ~9 ms, but the entrypoint drops unstaked pulls whose
  advertised gossip address is unroutable and pings that address before
  answering; a NAT'd container fails both halves). The page displays the
  verdict and the counters stay at zero; nothing is replayed, seeded or
  simulated. Full evidence: PHASE3-GOSSIP.md, Nov 27 addendum.

Flags: `--no-gossip` / `DEMO_GOSSIP=off`, `--gossip-cluster mainnet|devnet`,
`--gossip-dur` (per-run seconds before the supervisor restarts the binary;
session totals accumulate across restarts), `--gossip-advertise-ip` /
`DEMO_GOSSIP_ADVERTISE_IP` and `--gossip-advertise-port` /
`DEMO_GOSSIP_ADVERTISE_PORT` (passed to the binary as `advertise-ip=` /
`advertise-port=`; only useful on a host that receives unsolicited inbound
UDP on that port). **Rebuild `demo/bin/gossip` (and `SHA256SUMS`) before
setting them:** the older prebuilt binary matches `ip=` anywhere in its
command line and would take the advertise address as the entrypoint.

## Share card

`GET /og.png` renders a 1200×630 PNG (`demo/ogcard.py`, stdlib zlib + a
hand-authored 5×7 font) from the current session's real numbers: the gossip
verified total once it is non-zero, otherwise the ed25519 verify/s slice,
each with its same-session baseline, machine, commit and date. The page
wires it as `og:image`. `GET /live-demo.mp4` serves the dashboard clip
(`visuals/live-demo.mp4`, copied into the cloud image by the Dockerfile).

## Capacity

Viewers are capped by `DEMO_MAX_VIEWERS` (default 40): each viewer is one
SSE connection + thread; the benchmark lanes cost the same CPU with 1 or 40
viewers, and pause when nobody is watching. The gossip lane runs regardless
of viewers — it is a network client, not a benchmark.
