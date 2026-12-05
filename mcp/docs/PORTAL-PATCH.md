# Mirror the Lean MCP through mcp.clawdcompute.us (APPLIED 2026-12-05 to the live worker; version 8f09208e-886f-4a43-8080-695cdc17a693)

In bots-board-redesign/repo/worker.js, add to `MCP_UPSTREAMS` (tools are already named `lean_*`, so `nativePrefix: true`):

  { id: "lean", name: "Lean Solana client", url: "https://lean-mcp.clawdcompute.us/mcp", auth: false, nativePrefix: true,
    blurb: "Lean Solana client: proved theorems, sBPF execution in Lean semantics, differential test vs solana-sbpf (Agave's VM), vote conformance vectors, live crypto benchmarks. Public, read-only; arbitrary-source proof checking needs a bearer token and is not exposed through the portal." }

Then deploy the worker. Afterwards `tools/list` on https://mcp.clawdcompute.us/mcp should include lean_client_status … lean_benchmarks.
