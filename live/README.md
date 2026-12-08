# clawd-live — realtime front end

**Solana × Lean — Proofs, not promises.** A dark, Clawd Compute-styled live dashboard for the whole
Lean Solana client stack on Fly, served at <https://lean.clawdcompute.us/>.

```
browser ──SSE /api/events──▶ clawd-live (Node, zero deps)
                              ├─ 6PN  musebook-validator.internal:8080/status.json, /healthz   every 3 s
                              ├─ 6PN  musebook-gossip.internal:8080/status.json                every 3 s
                              ├─ 6PN  *.internal AAAA (which apps have running machines)       every 15 s
                              ├─ 6PN  musebook-prover.internal:8080/healthz  only if already running, every 60 s (never wakes it)
                              ├─ HTTPS musebook-lean-poc.fly.dev/mcp  lean_client_status every 20 s while someone is watching
                              ├─ HTTPS mcp.clawdcompute.us/mcp  tools/list every 5 min
                              └─ HTTPS api.mainnet-beta.solana.com getSlot/getEpochInfo every 5 s (reference)
```

Panels: live Fly topology, validator (slot, vote loop, RPC fallback, vote-account state), gossip
(pulls/pkts/pongs/pull responses, milestones, egress warnings), mainnet reference slot, Lean MCP
health, prover (cached, never woken), theorem explorer + axiom audit, live `lean_verify_proof`,
an sBPF assembler/playground (`lean_execute_sbpf`), the Lean-vs-solana-sbpf differential
(`lean_compare_agave`), vote conformance suites (`lean_vote_proof`), crypto benchmarks
(`lean_benchmarks`), and the MCP gateway with copy-paste agent config.

The public dashboard uses the Lean client MCP, not the operator prover at
<https://lean-mcp.clawdcompute.us/mcp>. Keep credentials out of the dashboard.

## Honesty / safety rules baked in
- Real data only. Anything unreachable renders as **unavailable** with the reason.
- No secrets. `LEAN_MCP_TOKEN` is never set here; `lean_verify_proof` is proxied only in its public
  `{module, theorem}` mode, the `{source}` mode is refused server-side.
- Tool proxy: whitelist + argument sanitising, per-visitor rate limit (~10/min), one heavy Lean job at
  a time, results cached 2–10 min and broadcast to every viewer.
- The prover is never woken: direct 6PN traffic bypasses fly-proxy, and it is only contacted when its
  `.internal` name already resolves.
- CSP `default-src 'self'`, no third-party scripts.

## Run / deploy
```
PORT=8080 node server.js            # locally (6PN panels show 'unavailable' off Fly)
fly apps create clawd-live -o personal
fly deploy . -c fly.toml --ha=false
fly ips allocate-v6 -a clawd-live && fly ips allocate-v4 --shared -a clawd-live
fly certs add live.clawdcompute.us -a clawd-live   # DNS: A + AAAA at Cloudflare, DNS-only
```

## Deployed
- App `clawd-live` (personal org, iad, 1× shared-cpu-1x 256 MB, always on), IPs 66.241.124.122 (shared v4) / 2a09:8280:1::23d:6996:0.
- `live.clawdcompute.us`: Cloudflare A + AAAA (DNS-only) → Fly, Let's Encrypt cert via `fly certs`.
- Screenshots of the first live run: `evidence/live-top.png`, `evidence/live-sbpf.png`.
