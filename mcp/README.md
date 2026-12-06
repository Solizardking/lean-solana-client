# Lean Solana client — MCP server and Fly deployment

A streamable-HTTP MCP server (`POST /mcp`, JSON responses, stdlib Python) plus a small live dashboard, deployed as the
Fly app `musebook-lean-poc` and served at <https://lean-mcp.clawdcompute.us> (also mirrored through the Clawd Compute portal,
see `docs/PORTAL-PATCH.md`). Every tool runs a real command or reads real files baked into the image; anything that cannot
be produced returns an explicit MCP tool error, never a faked result.

| Tool | Backed by |
|---|---|
| `lean_client_status` | Lean toolchain, build info, artifact hashes, CPU features probed by `live_crypto`, and the status endpoints of `musebook-gossip` / `musebook-validator` over Fly 6PN (`.internal`) |
| `lean_list_theorems` | theorem scan of solanaOS-lean `Poc/ Sbpf/ proofs/` + the image-build sorry gate and axiom audit transcripts |
| `lean_verify_proof` | live `lean`: `{module, theorem?}` re-imports a shipped module and prints axioms; `{source}` (bearer token required) kernel-checks arbitrary Lean 4 |
| `lean_execute_sbpf` | `sbpf-oracle eval` (Lean sBPF semantics; straight-line ALU64 subset) |
| `lean_compare_agave` | `sbpf-oracle gen` piped through the `sbpf-diff` harness against solana-sbpf 0.13.1 |
| `lean_vote_proof` | the lsc-compiled vote / tower / init / switch conformance binaries |
| `lean_benchmarks` | `live_crypto` vs openssl / libsodium bindings, same host, same run |

## Build and deploy
```
mcp/build-context.sh [path/to/solanaOS-lean]      # assembles mcp/.build-ctx and prints the deploy command
fly secrets set -a musebook-lean-poc LEAN_MCP_TOKEN=...   # enables {source} checks; never commit it
python3 mcp/tools/mcp_smoke.py https://lean-mcp.clawdcompute.us/mcp - '[["lean_client_status",{}]]'
```
The image build runs the sorry gate, `lake build`, the axiom audit and every vote vector and fails on any mismatch.

## Related deploy changes in this branch
* `deploy/status_server.py` + `deploy/fly/*`: read-only HTTP sidecar for the gossip capture (`/healthz`, `/status`), exposed on 443 and on `musebook-gossip.internal:8080`. The UDP capture is unchanged. `inbound_gossip` is true only for records / pongs / pull responses, not for stray datagrams.
* `deploy/vote/*`: `scripts/vote_loop.py` tries `HELIUS_RPC_URL` then falls back to `RPC_URL` on transport errors, 429 and 5xx; restart policy `on-failure` (5 retries); private status sidecar on `musebook-validator.internal:8080`. Still dry-run only.

## Honest limits
The sBPF model covers straight-line ALU64 programs only; the differential test is against the solana-sbpf interpreter, not a full
Agave validator; the vote vectors are byte-exact conformance tests, not a safety proof; benchmarks run on a shared vCPU and are noisy.
