# lean-solana-client

[![CI](https://github.com/Solizardking/lean-solana-client/actions/workflows/ci.yml/badge.svg)](https://github.com/Solizardking/lean-solana-client/actions/workflows/ci.yml)

**An experimental Solana research client in Lean 4, not a production validator. It does not replay the full ledger or vote on mainnet.**

The networking and cryptography experiments use `lsc`, the project's dependency-free Lean-to-x86-64 compiler, with raw futex IPC and runtime-dispatched SIMD crypto (SHA-NI, AVX-512-IFMA and VAES, with scalar fallbacks).

| Evidence | What it demonstrates |
|---|---|
| [Local TPU](PHASE2.md) | 10/10 Lean-signed transfers landed on a **local** Agave TPU over QUIC. This was not a cluster transaction test. |
| [Mainnet gossip capture](PHASE3-GOSSIP.md) | A recorded Fly run discovered 109 nodes and verified 213 gossip records. This was gossip observation, not replay or voting. |
| [Agave shred fixtures](PHASE3-SHREDS.md) | The Lean parser and verifier matched a 64-shred fixture generated offline by Agave v4.4.2. This was not a mainnet Turbine capture; erasure recovery and entry reassembly are pending. |
| [Program attestation](attest/README.md) | A read-only Python RPC check compares deployed ELF hashes and upgrade authority against pins. It trusts the RPC responses and is not a Lean proof or a safety audit. |

> “A lean Solana client would be easy to build if you build your own no-dependencies Lean ⇒ machine compiler and just use a raw low-level futex for IPC.”
>
> — toly (@toly), [x.com/toly/status/2125996862952083828](https://x.com/toly/status/2125996862952083828), Nov 26, 2026

This repo tests that thesis phase by phase, with real measurements. It's built by [@0rdlibrary](https://x.com/0rdlibrary) as a response to toly's post.

The [Lean Directory report](https://lean.directory/v1/tools/clawd-lean-solana-client) records an independent kernel check of eight compiler modules and 32 theorems at `4c7dda0`. Its scope excludes the PoC and Metaplex modules and does not cover the whole client.

## Crust integration (P0 research)

The client now has an experimental [Crust-language bookkeeping module](research/crust-integration/README.md), compiled through the pinned Crust compiler and compared against an independent integer oracle. Lean, lsc, the existing proofs and research history are preserved. This is a first source-language integration, not a native Crust validator or a new consensus implementation.

## GitHub Action: CLAWD Lean Solana Verify

[CLAWD Lean Solana Verify](docs/GITHUB-ACTION.md) checks standalone Lean kernel proofs in CI and can optionally build offline native unsigned message fixtures. It runs on Linux x86-64 and needs no secrets.

```yaml
- uses: actions/checkout@v4
- uses: Solizardking/lean-solana-client@v1
  with:
    proof-files: proofs/UnsignedMessage.lean
    native-fixtures: 'false'
```

| Input | Required | Default | Description |
|---|---|---|---|
| `proof-files` | yes | — | Newline-separated workspace-relative standalone `.lean` paths. |
| `native-fixtures` | no | `'false'` | Also build and oracle-check the experimental `lsc` unsigned message fixtures. |

| Output | Description |
|---|---|
| `proof-count` | Number of source files checked. |
| `toolchain` | Lean toolchain used. |
| `native-fixture-path` | Path to the 600-byte synthetic fixture, if requested. |

## Verify a Solana shred locally

On Linux x86-64 with the pinned Lean toolchain and Python 3:

```sh
lake build
bash scripts/build_shred_receipt.sh
python3 scripts/shred_receipt.py --leader-slot 1000 \
  --leader-pubkey "$(xxd -p -c 64 tests/shred/fixtures/leader.bin)" \
  tests/shred/fixtures/data_00.bin
```

The CLI checks one raw Agave-format Merkle shred against a slot and leader
key you supply. It emits a JSON receipt with the payload SHA-256, slot,
signed Merkle root, and a list of checks it did not perform. The sample
uses an Agave-generated fixture; it is not a mainnet capture. The receipt
does not establish leader-schedule authenticity, finality, or replay.

To check a whole capture next to an Agave node, use the batch verifier. It
takes raw shred files, a directory of them, or a `tcpdump -w` pcap, plus a
leader schedule you trust (`solana leader-schedule --output json` or an RPC
result). It returns one JSON receipt with, per slot and FEC set, the signed
Merkle root, the leader-signature result and any second signed root, every
rejected input with its reason, and the checks it did not perform, including
retransmitter signatures. It needs no wallet, keys or network access.

```sh
python3 scripts/lean_shred_verify.py --self-test
python3 scripts/lean_shred_verify.py --leader-schedule schedule.json \
  --port 8002 --pretty capture.pcap
```

`bash scripts/release_shred_verifier.sh 0.1.0` builds a pinned Linux x86-64
tarball that needs only Python 3.8+. Inputs, receipt fields, exit codes and
limits are in [docs/SHRED-VERIFIER.md](docs/SHRED-VERIFIER.md). It has been
tested on Agave-generated fixtures and synthesized captures, not on mainnet
shreds.

For a separate replay evidence check, see the [bank-hash transcript
comparison](docs/REPLAY-PARITY.md). It compares externally pinned artifacts
and does not execute a ledger.

## Progress

| Phase | Scope | Status |
|---|---|---|
| **P0** | Own backend: Lean IR → x86-64 → static ELF, tiny Lean runtime, futex SPSC ring ping-pong | ✅ done ([PHASE0.md](PHASE0.md)) |
| **P0.5** | Effect checker, register allocation, inlining, closures, Array/ByteArray, W^X ELF, IPC within ~1.1–1.3× of C latency (behind cached-index C on busy streaming) | ✅ done ([PHASE05.md](PHASE05.md)) |
| **P1** | SHA-256 / SHA-512 / ed25519 on ByteArray, SIMD intrinsics, crypto benchmarks | ✅ done: correct; scalar paths slower than tuned C, and runtime-dispatched SIMD landed Nov 27 — SHA-NI SHA-256, AVX-512-IFMA ed25519 field multiply, VAES AES-128-GCM ([PHASE1.md](PHASE1.md)) |
| **P2** | QUIC + TLS 1.3 client (AES-128-GCM, X25519, HKDF, key update) and a TPU client: a Lean-signed transfer lands on a local agave TPU | ✅ done: RFC 9001 A.1–A.3 byte-exact; interop with aioquic, quinn and agave; ~7.8× behind quinn on throughput ([PHASE2.md](PHASE2.md)) |
| **P3** | Gossip, shreds, erasure coding | ⏳ in progress: **gossip client v1 tested in a recorded mainnet capture** (Fly, dedicated IPv4: `nodes=109 records=213 verified=213 pullresp=40` in 254 s, all four capture milestones; [PHASE3-GOSSIP.md](PHASE3-GOSSIP.md), [deploy/README.md](deploy/README.md)); shreds slice 1 landed (Merkle shred parser + leader-signature verifier, passing against 64 offline fixtures generated by Agave v4.4.2's own Shredder; [PHASE3-SHREDS.md](PHASE3-SHREDS.md)); Reed–Solomon recovery in Lean (32:32, both chained layouts) and slot reassembly now tested via P4 slice 1 |
| P4 | Replay, SVM, accounts DB | ⏳ slice 1 landed: one Agave v4.4.2 slot (160 entries, 192 legacy and v0 transfers, 2 chained FEC sets) verified in Lean from shreds through Reed–Solomon recovery, deshred, entry parse, ed25519 sigverify and Proof of History to Agave's last hash, 11/11 incl. tamper cases ([PHASE4-POH.md](PHASE4-POH.md)); execution, SVM and accounts DB pending |
| P5 | Voting / consensus | ⏳ in progress: **slice 1 landed Nov 28, 2026** — byte-exact VoteStateUpdate encoder + signed vote transaction, vectors 3/3 ([PHASE5-VOTING.md](PHASE5-VOTING.md)). **Mainnet has been on Alpenglow since epoch 1064 (Oct 21, 2026)** and now runs **Agave 4.4.2**: votes are BLS peer-to-peer certificates, not transactions, so a Lean `UpdateVoteState` tx cannot vote. The vote loop is fail-closed; see [MAINNET-READINESS.md](MAINNET-READINESS.md). Tower / fork-choice, replay, and a Votor/BLS model remain open |

![Claim status](visuals/claim-proof.png)
*The thesis, claim by claim: what is proven so far and what is still pending.*

![Phase 2](visuals/p2-quic.png)
*Phase 2: handshake latency, upload throughput and P2 crypto, lsc against aioquic, quinn and openssl in the same session; 10/10 Lean-signed transfers landed on a local agave TPU.*

![Phase 0](visuals/phase0.png)
*Phase 0: the first pure-Lean futex ping-pong compiled by lsc.*

![Phase 0.5 before/after](visuals/phase05-before-after.png)
*Phase 0.5 (before the streaming fixes): Phase 0 vs P0.5 vs a gcc -O2 C baseline, from an earlier session. For current lsc vs C numbers see [Benchmarks](#benchmarks-real-numbers).*

## Proof certificates, a Lean Metaplex slice, and Winternitz agents

A side track from the client phases. It is a kernel-checked model of the Metaplex slice these certificates and agents actually use, plus a Pinocchio program that follows the same vectors. It is not a replacement for live Metaplex Core, and it does not touch the official Agent Identity or Agent Tools programs.

Linking a token to an agent is permanent. The p-token agent below has an empty token slot until you say otherwise. Nothing in this slice was signed or sent on mainnet.

This slice landed on `master` in [#13](https://github.com/Solizardking/lean-solana-client/pull/13) (docs), [#14](https://github.com/Solizardking/lean-solana-client/pull/14) (models and proofs), and [#9](https://github.com/Solizardking/lean-solana-client/pull/9) (`no_std` panic handler for the p-agent registry). Review branches based at `df56a8f` ([#10](https://github.com/Solizardking/lean-solana-client/pull/10), [#11](https://github.com/Solizardking/lean-solana-client/pull/11), [#12](https://github.com/Solizardking/lean-solana-client/pull/12)) were the per-piece diffs.


![Metaplex slice claims](visuals/metaplex-claims.png)
*What this slice proves, what landed on devnet, and what is still waiting.*

### Proof certificates

Each name in `Metaplex/Certificates.lean` `proofSet` is one Metaplex Core asset in one collection. The set is the existing modules under `proofs/` plus the theorems added for this slice: 32 assets, all distinct.

Every asset carries its own Royalties plugin:

- Basis points are `400 + (index % 5) * 50`, so the cycle is 400, 450, 500, 550, 600.
- Creators are clawd at 70% and prover at 30%. The shares sum to 100.
- The rule set accepts a transfer invoked by the allowlisted program and rejects one invoked by a program outside that list.
- An asset-level Royalties plugin overrides the collection plugin. The collection plugin is 100 basis points with a single 100% creator. With the asset plugin present, the transfer uses the asset's basis points.

`gallery/index.html` is the static proof-certificate page. The fleet dashboard (`live/`) and Lean MCP server (`mcp/`) contain the theorem explorer and `lean_verify_proof` tool integration. The generator is deterministic (no clock, no network):

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean --run Metaplex/GalleryMain.lean -- gallery gallery
```

The checked-in [gallery page](gallery/index.html) is the source of truth: one plate per proof, with the proof id, basis points, and creators. The public prover is a separate surface. `proofs/Certificates.lean` and `proofs/MetaplexCore.lean` are the kernel checks (`lake env lean`, no `sorry`).

![Proof certificates](visuals/proof-certificates.png)
*32 certificates, the royalty cycle, and the allowlist rule.*

### Lean Core, Agent Registry, and the p-agent program

`Metaplex/Core.lean` covers an asset in a collection, royalty enforcement on transfer, and the asset-signer PDA. The signer seeds are the bytes of `mpl-core-execute` followed by the asset. That is the account that executes on the agent's behalf.

`Metaplex/Registry.lean` covers:

- Identity registration. The PDA seeds are the bytes of `agent_identity` followed by the asset.
- At most one executive profile per authority. A second profile for the same authority fails.
- Delegate, and revoke. After revoke, a later execute fails.
- A token slot that stays empty until it is set. Once set, it cannot be changed, replaced, or unset.

`proofs/AgentRegistry.lean` checks the empty p-token registration, the rejected second set, the rejected unset, the rejected second executive, and revoke blocking execute.

`programs/p-agent-registry` is a Pinocchio 0.9.3 program (`no_std` on Solana, zero-copy). The account image is 66 bytes, shared with `Metaplex/Vectors.lean`: discriminator, 32-byte asset, token tag, 32-byte mint. Instruction 0 registers an agent and writes a zero mint with tag 0. Instruction 1 binds a mint once. A second bind returns custom error 1. The host test builds a real Solana input buffer, calls `pinocchio::entrypoint::deserialize`, then `process_instruction`. The p-token vector's steps are `register` only.

```bash
cd programs/p-agent-registry
cargo test -- --nocapture --test-threads=1
```

On Solana the entry is `program_entrypoint!`, `default_allocator!`, and `nostd_panic_handler!`. `entrypoint!` only installs a panic hook that needs `std`, so a fully `no_std` SBF build does not link with it. That fix is pull request [#9](https://github.com/Solizardking/lean-solana-client/pull/9).

Devnet only, paid by the existing funded key. Program [`Agy1j3o23rcW8JDcDt2ZJWXKSGLziukwK4Ch33eJ1iy7`](https://explorer.solana.com/address/Agy1j3o23rcW8JDcDt2ZJWXKSGLziukwK4Ch33eJ1iy7?cluster=devnet). Agent account [`GpztN718LD6rbmzhUN6HQXgvMAKqa7CBQcojtV9tH8h5`](https://explorer.solana.com/address/GpztN718LD6rbmzhUN6HQXgvMAKqa7CBQcojtV9tH8h5?cluster=devnet), created and registered in [one transaction](https://explorer.solana.com/tx/2HiuUVYCmv9cPe5ucQnaofoHBABbUxP9ReU1vKceeqvmTrS634cyTsMKM7AZAFKjsUnxbFCHzA19c83z7DCjX2y1?cluster=devnet). The account is 66 bytes, discriminator 1, token tag 0, mint bytes zero. Bind, `setToken`, and `setAgentTokenV1` were not sent. The unsigned artifact `Metaplex/devnet-register-unsigned.json` records the same empty slot (`"token": null`, `"setToken": false`).

![p-agent registry](visuals/p-agent-registry.png)
*Register leaves the token slot empty. A second bind is rejected, and the p-token agent never sends it.*

#### Deploy to devnet with no SOL (0tx.io/draft)

`build.rs` reads `P_AGENT_REGISTRY_ID` (base58) and writes the program's `ID`, so the same source builds for any address. With it unset the ELF is byte-identical to the build before `build.rs` existed (sha256 `adb8e9c7…3b5c`, sBPF v3, Pinocchio 0.9.3, platform-tools v1.57), and `tests/registry.rs` pins the default ID.

[0tx.io/draft](https://0tx.io/draft) leases a devnet program ID and pays the rent from a pooled lease, so a deploy needs no SOL, key, or API key. `scripts/draft_deploy.py` drives it with the standard library only:

```bash
python3 scripts/draft_deploy.py info      # live terms and pool state, read-only
python3 scripts/draft_deploy.py deploy    # reserve, build with that ID, upload, poll
python3 scripts/draft_deploy.py close <lease_id>
```

`deploy` reserves a real lease on a third-party service and uploads the `.so`, so it only runs when you call it. The lease secret goes to `.draft-lease.json` (mode 0600, git-ignored) and is never printed. The script refuses to upload anything that is not sBPF v3+, because devnet rejects v0 to v2. Leases last 7 days. 0tx holds the upgrade authority for the lease and reclaims the rent when it ends, so the program ID is not permanent and is not the existing `Agy1j3o2…` deployment.

### Post-quantum agents (Winternitz)

`Metaplex/Winternitz.lean` states the parameter set next to the spec. Width w = 16, so each digit is a nibble and each chain is 15 hashes long (`pk = H^15(sk)`). A message is three nibbles (a tag and two payload nibbles) plus a two-nibble checksum `Σ (15 − dᵢ)`, five chains in total. `H` is a 32-bit mixer the kernel can evaluate. It is not SHA-256, not Keccak, not RFC 8391's w = 16 / 67-chain construction, and not the Solana-vault w = 256 / 34-chain construction.

Moving funds and performing an action each succeed only under a valid Winternitz signature. An Ed25519-shaped 64-byte blob is rejected. Success appends the key id to `used`. The same key then rejects a replay and a second distinct message. A fresh key authorizes exactly once. Fund and action therefore use two keys.

`proofs/WinternitzAgents.lean` checks `fundThenAction = .ok { funds := 16, actions := [9], used := [2, 1] }`: the agent starts at 20, moves 4 to destination 7, and the action id is 9. A failed verify does not consume the key.

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean proofs/MetaplexCore.lean
lake env lean proofs/AgentRegistry.lean
lake env lean proofs/Certificates.lean
lake env lean proofs/WinternitzAgents.lean
```

Run those one at a time. Four parallel `lake env lean` processes can fail while synthesizing `Decidable` instances. That is a lake scheduling quirk, not a counterexample.

![Winternitz agents](visuals/winternitz-agents.png)
*One fresh key authorizes one fund move or one action. Reuse is rejected.*

## Fleet, live dashboard, and Lean MCP

Public Lean Solana work is branded **SolanaOS**. Musebook is the provider; Clawd is the mascot.

| Surface | What it is |
|---|---|
| [live.clawdcompute.us](https://live.clawdcompute.us) | Legacy fleet dashboard host (returned HTTP 503 when checked on Dec 10, 2026). Source in `live/`: Fly topology, validator and gossip status, mainnet reference slot, theorem explorer, sBPF playground, Lean-vs-Agave differential, vote conformance, crypto benchmarks |
| `mcp/` | Lean MCP server source (not an inventory of tools registered on the hosted gateway): `lean_client_status`, `lean_list_theorems`, `lean_verify_proof`, `lean_execute_sbpf`, `lean_compare_agave`, `lean_vote_proof`, `lean_benchmarks`, plus the fleet-status tools from [#20](https://github.com/Solizardking/lean-solana-client/pull/20) |
| [Lean Solana client demo](https://musebook-lean-poc.fly.dev/) | Hosted proof-of-concept landing page; not a validator or a live replay service |
| [Proof-certificate gallery source](gallery/index.html) | Checked-in, generated gallery |
| [Clawd Lean Prover](https://prove.clawdcompute.us/) | Public prover landing page, not the certificate gallery |
| SolanaOS Kit (`sos/`) | Write and prove on-chain programs in Lean; see [the kit section](#solana-programs-in-lean-sos-solanaos-kit) |

The MCP image build is supposed to run the sorry gate, `lake build`, the axiom audit and the vote vectors. Fly app names (`musebook-lean-poc`, `musebook-gossip`, `musebook-validator`) are unchanged for now so DNS and 6PN links keep working.

## Live demo (local lsc dashboard)

```bash
./demo/run.sh            # builds lsc + the live programs, then serves http://127.0.0.1:8787/
PORT=9000 ./demo/run.sh --serial --slice 2.5    # options: --serial (no lane overlap), --always, --ring-cpus 2,4, --crypto-cpu 6
```

A dashboard that runs the **real lsc-compiled static binaries** next to C / openssl / libsodium baselines and streams every batch (~100 ms) to the browser over Server-Sent Events. Nothing on the page is hardcoded; every value is parsed from a line one of the processes printed during the current session, and the raw lines are shown on the page.

- **Ping-pong round trip** (busy-poll / futex / hybrid): live round-trips/s, exact p50/p99/p99.9 from a per-round-trip TSC histogram, and an animated latency histogram, lsc vs gcc -O2 C.
- **Streaming one-way** ns/msg for all three wait modes, checksum verified every batch.
- **P1 crypto**: SHA-256 (scalar, AVX2 8-way, and a SHA-NI path selected by runtime CPUID dispatch), SHA-512, ed25519 verify/sign versus openssl (hashlib, pyca/cryptography) and libsodium (PyNaCl). Digests are checked against hashlib and signatures against libsodium on every batch.
- Labels the machine and session (CPU, vCPUs, virtualisation, kernel, repo commit, ELF facts) and lists the caveats: the orange C ring rows have **no cached head/tail indices** (like the Phase-0 baseline) and the yellow "C + cached idx" rows add the same trick lsc uses. On crypto, lsc still **trails openssl/libsodium** overall, but the gap narrowed on Nov 27: SHA-256 has a SHA-NI path (runtime-dispatched, scalar fallback), ed25519 field multiplication has an AVX-512-IFMA path, and AES-GCM has a VAES two-block path. The demo page shows the SIMD feature set probed from the real lsc binary at runtime (CPUID + XCR0), not hardcoded text.

Pieces: `demo/prog/live_ring.lean` and `demo/prog/live_crypto.lean` (built by lsc into `out/live_ring` and `out/live_crypto`), `demo/c/ring_live.c` (the C reference, which uses the same protocol and output format), `demo/baselines.py` (openssl and libsodium), `demo/server.py` (Python stdlib only), and `demo/web/index.html` (no external assets). It binds to 127.0.0.1 only, uses no secrets, and pauses benchmarking while no browser is connected.

**Cloud copy:** `demo/Dockerfile` (build context is the repo root) packages the same demo for Railway or any container host. It uses the prebuilt, byte-for-byte deterministic lsc ELFs in `demo/bin/` (checked against `SHA256SUMS`), builds the C reference ring with gcc, binds to `0.0.0.0:$PORT` and shows a shared-cloud-vCPU banner. Benchmarks run only while a browser is connected. All tabs watch the same stream, the first connected tab is the only one that can pin a workload, and viewers are capped (`DEMO_MAX_VIEWERS`, default 40). On small containers it picks CPUs from its affinity mask and runs the two lanes one after the other.

The cloud demo also runs the **gossip client live against mainnet** (a third lane in `demo/server.py`): its own status lines — signatures verified, distinct nodes seen, bad count — stream to the page's firehose section, and `/og.png` renders a shareable card from the session's real numbers. Whether inbound UDP reaches the container is itself reported on the page, honestly, from the binary's packet counter. See `demo/README.md`.

![Live demo](visuals/live-demo.png)
*Live dashboard captured on the dev VM. Recording: [visuals/live-demo.mp4](visuals/live-demo.mp4) · [gif](visuals/live-demo.gif).*

## Gossip client (P3, first slice)

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build                                                  # builds lsc itself
./.lake/build/bin/lsc build out/gossip prog/pp_lib.lean prog/crypto/util.lean \
  prog/crypto/sha2_compress.lean prog/crypto/sha256ni.lean prog/crypto/sha2.lean prog/crypto/ed25519_gen.lean \
  prog/crypto/ed25519.lean prog/gossip/strdata.lean prog/gossip/net.lean \
  prog/gossip/wire.lean prog/gossip/gossip.lean
./out/gossip loopback        # self-test: PASS = the whole stack works
./out/gossip                 # devnet, 45 s   (flags: mainnet, dur=NN, ip=A.B.C.D)
bash tests/run_gossip.sh     # vectors + probe + loopback
```

A Solana gossip spy node in pure Lean: ephemeral ed25519 identity, signed
PullRequests, byte-exact bincode parsing of every common CrdsData variant,
**every record's signature verified** with the repo's own ed25519, Ping →
Pong, and a distinct-node census — over raw UDP syscalls, no new compiler
intrinsics. Proven end-to-end on loopback (nodes=2, verified=2, bad=0) with
hand-computed wire vectors; earlier sandbox runs sent 15 signed pulls per cluster without responses. The later Fly capture with a dedicated IPv4 address did receive mainnet gossip. See [PHASE3-GOSSIP.md](PHASE3-GOSSIP.md) for both runs.

## How it works

```mermaid
flowchart LR
  A[Lean 4 source<br/>prog/*.lean + rt/*.lean] --> B[Lean frontend<br/>elaboration only]
  B --> C[Lean IR<br/>λRC / IR.Decl]
  C --> D[lsc: effect checker<br/>LCNF + IR token chains]
  D --> E[lsc: inliner]
  E --> F[lsc: linear-scan<br/>register allocation]
  F --> G[lsc: codegen<br/>+ intrinsics]
  G --> H[x86-64 encoder<br/>Lsc/X64.lean]
  H --> I[ELF writer<br/>static, R-X / RW]
```

Lean is used only as a frontend. Everything after the IR is written in Lean (`Lsc/`), so there's no C compiler, no `lean -c`, no libc and no assembler in the output path. The runtime (bump allocator, arrays, process start) is written in Lean on top of the intrinsics (`rt/Runtime.lean`).

**Futex SPSC ring** (`prog/pp_lib.lean`), shared memory between two processes:

```mermaid
flowchart LR
  P[Producer] -- "store slot, store head" --> R
  subgraph R[shared ring, 128 B lines]
    H[head @0] --- T[tail @128] --- W[waiting @256] --- PC[producer's cached tail @384] --- CC[consumer's cached head @512] --- S[slots @640 ×1024]
  end
  R -- "load head (only when cache says empty)" --> C[Consumer]
  C -- "store tail" --> R
  P -. "FUTEX_WAKE if waiting" .-> C
  C -. "FUTEX_WAIT on head" .-> R
```

Busy-poll, pure-futex and hybrid (spin, then sleep) modes are all supported. A Dekker-style `mfence` handshake on `waiting` prevents lost wakeups.

## Benchmarks (real numbers)

Two processes on separate cores of an 8 vCPU Xeon VM (Linux 6.12). Ranges are min–max over repeated interleaved runs. The machine shares its host with other workloads, so expect noise. Raw output is in `evidence/`.

**IPC, current numbers (live-demo session, Nov 26, 2026):** lsc is within ~1.1–1.3× of gcc -O2 C on ping-pong latency, ahead in futex streaming (353 vs 503 ns/msg), and ~2.6× behind a cached-index C ring on busy streaming (24.2 vs 9.2 ns/msg).

Measured by the live demo (`./demo/run.sh`), with lsc and both C rings taking turns on the same two cores. Each value is the slice average logged in `evidence/live_demo_session.txt`. Lower is better except round trips/s.

| Metric | **lsc (pure Lean)** | gcc -O2 C, no cached idx | gcc -O2 C + cached idx | lsc vs best C |
|---|---|---|---|---|
| Ping-pong RTT p50, busy-poll | **494 ns** | 438 ns | 425 ns | 1.16× slower |
| Ping-pong RTT p99, busy-poll | **606 ns** | 546 ns | 570 ns | 1.11× slower |
| Ping-pong round trips/s, busy-poll | **1.88 M** | 1.81 M | 1.95 M | 0.96× |
| Ping-pong RTT p50, hybrid | **488 ns** | 376 ns | — | 1.30× slower |
| Ping-pong RTT p50, futex only | **7.04 µs** | 7.07 µs | — | parity |
| Stream, busy-poll (ns/msg) | **24.2** | 20.5 | 9.2 | 2.6× slower |
| Stream, hybrid (ns/msg) | **157** | 162 | — | parity |
| Stream, futex only (ns/msg) | **353** | 503 | — | 1.4× faster |
| Binary | static, no libc, 28 KB, no RWX | dynamic (glibc) | dynamic (glibc) | |

The C ring (`demo/c/ring_live.c`) uses the same protocol and output format as the lsc ring and is a reference only, never linked. The "no cached idx" build matches the original Phase-0 baseline. The "+ cached idx" build adds the same cached head/tail trick lsc uses, so it's the fair comparison for algorithm and compiler together. Single shared VM, so expect noise between sessions.

**Superseded:** an earlier session (P0.5) reported stream 17–29 ns/msg against a C baseline at 18–42 and ping-pong "level with C". That C baseline had no cached indices and was run under different machine conditions. Those numbers are kept for history in [PHASE05.md](PHASE05.md) and `evidence/p05_step1_runs.txt`, but the table above replaces them.

<details><summary>Earlier P0.5 session table (superseded)</summary>

| Metric | Phase 0 | P0.5 final | gcc -O2 C baseline (no cached idx) |
|---|---|---|---|
| Stream, busy-poll (ns/msg) | 84–97 | 17–29 | 18–42 |
| Ping-pong RTT p50, busy-poll | 678–681 ns | 521–552 ns | 532–568 ns |
| Ping-pong round trips/s, busy-poll | 1.38–1.41 M | 1.65–1.78 M | 1.67–1.80 M |
| Ping-pong RTT p50, hybrid | 643–715 ns | 479–600 ns | — |
| Ping-pong RTT p50, futex only | 7.4–7.8 µs | 7.0–7.4 µs | — |

</details>

### Phase 1: crypto (pure Lean, compiled by lsc)

| Metric | lsc scalar | lsc AVX2 | Reference (same machine, not linked) |
|---|---|---|---|
| SHA-256 | 113–130 MB/s | 301–338 MB/s (8 messages in parallel) | openssl 1,867–1,878 MB/s (SHA-NI) |
| SHA-512 | 150–164 MB/s | — | openssl 830–836 MB/s |
| ed25519 verify | 2,892–3,007 /s | — | openssl 11.0–11.4k/s · libsodium 22.2–23.6k/s |
| ed25519 sign | 2,488–2,608 /s | — | openssl 27.5–30.8k/s · libsodium 57.8–60.3k/s |

Correctness:
- **SHA-2:** the FIPS 180-4 vectors (including the empty input, `"abc"` and 1M `'a'`) and every length 0..300 match hashlib.
- **ed25519:** all RFC 8032 §7.1 vectors pass (keygen, sign, verify); tampered R, S and message are rejected, as is S + L malleability, and 200 random cross-checks against libsodium pass.

Speed is still the open gap, but smaller: SHA-NI landed Nov 27 (≈5.8× the scalar path in same-session interleaved runs), signing still uses no precomputed tables. Details and the constant-time notes are in [PHASE1.md](PHASE1.md).

**SIMD upgrade (Nov 27, 2026, AMD EPYC 9D25 build VM — a shared, heavily contended host that day; openssl's own SHA-256 read ≈44% of its quiet-session number, so treat absolutes as depressed and trust the interleaved ratios).** Runtime CPUID detection (`Cpu` in `rt/Intrinsics.lean`: CPUID leaves 1/7 + XCR0 OS-support gating) drives per-algorithm dispatch; every path keeps a working fallback and is forced-path tested. SHA-256: scalar ≈28 MB/s → **SHA-NI ≈163 MB/s** (openssl same session ≈825 MB/s). ed25519: the AVX-512-IFMA `fmul` is limb-exact against the scalar multiply (4,000 random muls + 2,000 squares) and passes the full RFC 8032 / libsodium suites on the dispatched path; measured single-op verify ≈1,230/s vs ≈1,420/s for the scalar-forced build in interleaved runs — parity-to-slightly-behind for single operations, because one `fmul` doesn't amortise the vector setup under lsc's token-threaded memory model; the payoff is expected from batched verification (follow-up). libsodium same session: ≈12.0k verify/s, ≈37.0k sign/s. AES-128-GCM (1,200 B packets): VAES path ≈207 MB/s vs ≈178 MB/s with dispatch forced off (GHASH stays 128-bit serial and dominates); openssl ≈2,670 MB/s. SHA-512 stays scalar — Zen 5 has no SHA-512 ISA extension. Raw transcripts: `evidence/simd/`.

### Phase 2: QUIC + TLS 1.3 (pure Lean, compiled by lsc; loopback)

| Metric | lsc | Reference (same session, not linked) |
|---|---|---|
| Handshake (quinn server) | 3.7 ms | aioquic client 5.5 ms |
| Handshake + client cert (local Agave TPU; measured on 4.3.1 — **mainnet is Agave 4.4.2**) | 4.4 ms | aioquic client 5.2 ms |
| Upload, one stream → quinn | 178 MB/s | quinn-perf 1,393 MB/s · aioquic 26 MB/s |
| AES-128-GCM seal, 1,200 B | 438 MB/s | openssl 5,778 MB/s |
| X25519 | 4,739 /s | openssl 35,050 /s |
| SOL transfer, built and signed in Lean, via TPU QUIC → local test validator | 10/10 landed | |

Correctness: the RFC 9001 Appendix A packet protection is byte-exact; the GCM/HMAC/HKDF/X25519 RFC and NIST vectors pass; interop with aioquic, quinn (including 1-RTT key update) and agave; 48,000 fuzz cases. Scope and gaps are in [PHASE2.md](PHASE2.md).

## Intrinsics

Effectful intrinsics take and return a `UInt64` sequencing token, and the effect checker enforces the chain (`rt/Intrinsics.lean`):

`syscall6` (sockets, poll, getrandom and clock are plain syscalls, `prog/net/sys.lean`) · `load8/16/32/64` · `store8/16/32/64` · `xadd64` · `xchg64` · `cas64` · `mfence` · `pause` · `rdtsc` · `futexWait` · `futexWake` · `writeStr` · `bytesPtr` · `bytesAlloc`.

**SIMD** (AVX2/SSE, VEX-encoded by lsc, with explicit vector registers v0–v15 as token-threaded machine state): `vload`/`vstore` (256-bit), `vload128`/`vstore128`, `vbcast32`, `vadd32`, `vadd64`, `vadd32m`, `vxor`, `vand`, `vor`, `vandn`, `vshufb`, `vsrl32`, `vsll32`, `vsrl64`, `vsll64`. **AES-NI / PCLMUL** (VEX.128): `vaesenc`, `vaesenclast`, `vaesencm`, `vaesenclastm` (round key from memory), `vxor128m`, `vclmul` (imm literal). **SHA-NI** (legacy-encoded, REX-extended for xmm8–15): `sha256rnds2`, `sha256rnds2m`, `sha256msg1`, `sha256msg2`, `sha256msg2m`, plus the xmm widening helpers `vadd32x`, `vadd32xm`, `vshufbx`, `vsrl32x`, `vsll32x`, `vshufd`, `vpalignr`, `vunpacklo64`, `vunpackhi64`. **AVX-512** (EVEX-encoded, zmm0–31): `vload512`, `vstore512`, `vbcast32z`, `vbcast64z`, `vadd32z`, `vadd64z`, `vsub64z`, `vxorz`, `vandz`, `vorz`, `vandnz`, `vshufbz`, `vpermq`, `vsrl32z`, `vsll32z`, `vsrl64z`, `vsll64z`, `vmadd52lo`, `vmadd52hi`, `vaesencz`, `vaesenclastz`, `vclmulz`; VAES/VPCLMULQDQ also in VEX-256 form (`vaesenc256`, `vaesenclast256`, `*256m`, `vclmul256`). **CPUID**: `cpuidA/B/C/D`, `xgetbv`, and the `Cpu` feature cache (AVX-512F/BW/DQ/VL, IFMA, VBMI/2, VNNI, BF16, SHA-NI, VAES, VPCLMULQDQ, AVX2, AES-NI — gated on XCR0 OS support) that the crypto dispatch branches on.

**Pure** (single instructions): `after` (token join), `afterBytes`, `globals` (the bss base), `bswap32/64`, `rotr32/64`, `mulHi` (high 64 bits of the 128-bit product), `strData`, `strLen`.

## Supported / unsupported

**Supported:** `UInt8/16/32/64`, `USize`, `Bool`, small `Nat` (tagged, < 2^62), structures and inductives (ctor/proj/sproj/case), self tail calls compiled to loops, join points, closures (`pap`/`ap` with exact, under- and over-application), `Array` and `ByteArray` (persistent, O(1) for linear use), string literals, SHA-256/SHA-512/ed25519 (`prog/crypto/`), AVX2/AVX-512/SHA-NI/VAES vector intrinsics with runtime CPUID dispatch, and `--no-ra`/`--no-inline` modes.

**Not yet:** bignum `Nat`, reference counting/GC (the arena is never freed), `Float`, `String` operations beyond literals, multi-module imports (sources are concatenated), mutual tail calls, and the Lean panic runtime (panics trap with `ud2`).

## Limits (honest)

- Memory is a 16 GiB `MAP_NORESERVE` bump arena with no free. Each array update allocates a 48 B version handle (~45 ns/op), and an ed25519 verify allocates about 614 KB (up from 394 KB on Nov 27: the token-threaded field ops return value+token pairs), so crypto loops rewind the arena per operation (`CU.arenaMark`/`arenaReset`).
- The crypto runs 4–23× slower than openssl/libsodium. Its constant-time behaviour is by construction only, not audited.
- `Nat` overflow past 2^62 traps instead of promoting to a bignum.
- The crypto is unaudited and not for real keys (see [SECURITY.md](SECURITY.md)).
- The QUIC/TPU path uses one connection and one stream per run. Its recorded interop tests are local (aioquic, quinn and a local Agave validator). The separate UDP gossip path has a recorded mainnet capture. See [PHASE2.md](PHASE2.md) for what QUIC/TLS features are missing.
- The QUIC data path doesn't allocate, but each handshake leaves ~1.5 MB in the never-freed arena.

## Quickstart

```sh
# Lean v4.36.0 via elan (see lean-toolchain), Linux x86-64
lake build
./bench.sh   # one command: builds, runs the vector suites, benchmarks vs same-machine
             # openssl/libsodium/gcc baselines, prints ONE paste-ready table (losses included);
             # raw output in evidence/bench-<date>.txt. Expect ~10–25 min on a small VM.
./tests/run_effects.sh && ./tests/run_closures.sh && ./tests/run_arrays.sh
./tests/run_simd.sh                                 # CPUID mask + one instruction per SIMD family
./tests/run_sha.sh && ./tests/run_ed25519.sh        # needs python3 (+ PyNaCl) as a test oracle
./tests/run_p2_crypto.sh && ./tests/run_quic.sh     # P2 crypto + RFC 9001 Appendix A (pyca/cryptography oracle)
./tests/run_gossip.sh && ./tests/run_vote.sh       # P3 gossip vectors + loopback, P5 vote byte vectors
./tests/run_shred.sh                               # P3 Merkle shred parse + root + leader signature: Python-built set + 64 real Agave shreds
./tests/run_poh.sh                                 # P4 slice 1: Agave slot -> shreds, FEC, deshred, entries, sigverify, PoH
python3 scripts/attest_programs.py attest/percolator-mainnet.json   # read-only: deployed bytecode + upgrade authority vs pinned hashes
./tests/run_quic_interop.sh                        # needs aioquic; optional quinn-perf and a LOCAL solana-test-validator
./.lake/build/bin/lsc build out/pingpong prog/pp_lib.lean prog/pingpong.lean && ./out/pingpong
./.lake/build/bin/lsc build out/stream   prog/pp_lib.lean prog/stream.lean   && ./out/stream
file out/pingpong   # ELF 64-bit LSB executable, statically linked
```

`lsc dump <files>` prints the Lean IR; `lsc build [--no-ra|--no-inline] <out> <files…>` writes the ELF plus `<out>.map` (a symbol map for `perf`).

## Layout

| Path | What |
|---|---|
| `Main.lean` | `lsc` driver: frontend → checks → inline → codegen → ELF |
| `Lsc/X64.lean` | x86-64 instruction encoder and label resolution |
| `Lsc/Codegen.lean` | IR → machine code, builtins, intrinsics, closures, `apply` |
| `Lsc/RegAlloc.lean` | linear-scan register allocator |
| `Lsc/Inline.lean` | IR-level inliner using join points |
| `Lsc/Effects.lean` | token-chain effect checker (LCNF + IR) |
| `Lsc/Elf.lean` | static ELF writer (R-X text, RW bss) |
| `rt/` | intrinsic declarations and the Lean runtime (allocator, arrays, start) |
| `prog/` | ring library, ping-pong, stream, and micro-benchmarks |
| `prog/crypto/` | SHA-2 (+ SHA-NI SHA-256), AVX2 8-way SHA-256, ed25519 (+ strict verify, AVX-512-IFMA multiply), X25519, AES-128-GCM (VAES wide CTR), HMAC/HKDF (`*_gen.lean` are generated by `scripts/gen_*.py`), benchmarks |
| `prog/net/` | raw Linux UDP/poll/getrandom/clock syscalls |
| `prog/quic/` | QUIC v1 packet protection (`proto.lean`), the QUIC + TLS 1.3 client (`client.lean`), the generated client-cert DER, the `lsc-quic` driver |
| `prog/solana/` | legacy transfer transaction builder, the `lsc-tpu` driver, and the P5 vote encoder / signed vote tx (`vote.lean`) |
| `prog/gossip/` | P3 gossip spy node: bincode CrdsData parser, signed PullRequests, Ping/Pong, UDP loop |
| `prog/shred/` | P3 Merkle shred parser and verifier (Agave 4.4.2 layout): headers, Merkle root from the in-shred proof, leader signature; Reed–Solomon recovery (`fec.lean`) |
| `prog/entry/` | P4 slot front end: deshred, wincode `Vec<Entry>` parse (legacy and v0 messages), ed25519 sigverify, Proof of History verify |
| `attest/`, `scripts/attest_programs.py` | read-only on-chain attestation: is the deployed program the pinned build, and does it still have an upgrade authority? Pin files, findings and how to run in [attest/README.md](attest/README.md); recorded runs in `evidence/attest/` |
| `tests/` | effect, closure, array, SHA, ed25519, P2 crypto, RFC 9001, QUIC fuzz and interop, gossip wire and vote byte-vector tests (RFC 8032 vectors in `tests/crypto/vectors/`) |
| `demo/` | live dashboard: lsc live programs, C/openssl/libsodium baselines, stdlib server, single-page UI (`./demo/run.sh`) |
| `evidence/` | raw benchmark output, strace, and the throwaway C baseline |
| `visuals/`, `scripts/visuals/` | charts, plus the script that regenerates the claim chart |

## Roadmap

1. **P1.5, crypto speed:** ~~SHA-NI intrinsics~~ (landed Nov 27, with AVX-512-IFMA ed25519 and VAES GCM), 4-way AVX2 SHA-512, fixed-base tables for signing, a mulx/adx field, batch verify (where the IFMA path should pay off), widening sha256x8 to AVX-512, and dudect-style timing tests.
2. Memory: uniqueness/region policy, then RC, so linear updates stop allocating.
3. **P2.5:** QUIC speed (sendmmsg/GSO, aggregated GHASH, VAES/AVX2), pacing and time-threshold loss, multiple connections and streams, a test against a remote testnet TPU (only with explicit approval), RC so a long-running sender stops leaking ~1.5 MB per handshake.
4. **P3–P5:** gossip, shreds and erasure coding, replay/SVM/accounts DB, voting. This is the real test of “easy”.

## Design rules

- Neither gcc nor the Lean C backend is ever in the output path. gcc builds only throwaway comparison baselines.
- Pure Lean only: no assembly files and no C stubs. Syscalls, atomics, fences, futex and SIMD are compiler intrinsics.
- Effects are explicit tokens, checked before codegen.
- Report real numbers only, as ranges, with the raw output committed.

## Docs

[RESEARCH.md](RESEARCH.md) (feasibility) · [PHASE0.md](PHASE0.md) · [PHASE05.md](PHASE05.md) · [PHASE1.md](PHASE1.md) · [PHASE2.md](PHASE2.md) · [PHASE3-GOSSIP.md](PHASE3-GOSSIP.md) · [PHASE5-VOTING.md](PHASE5-VOTING.md) · [MAINNET-READINESS.md](MAINNET-READINESS.md) · [mcp/README.md](mcp/README.md) · [live/README.md](live/README.md) · [docs/COMPETITIVE.md](docs/COMPETITIVE.md) · [CONTRIBUTING.md](CONTRIBUTING.md) · [SECURITY.md](SECURITY.md) · [LICENSE](LICENSE) (MIT)

## Acknowledgements

[MidTermDev/lean-Solana-client](https://github.com/MidTermDev/lean-Solana-client) (MIT) was the architecture guide for P2: its syscall-wrapper layer, wire fuzzing and lib layering. No code was copied. agave's `solana-tls-utils` (Apache-2.0) defined the TPU client-cert layout, which was re-encoded rather than copied. aioquic, quinn and solana-test-validator served as interop peers.

## Solana programs in Lean: `sos/` (SolanaOS Kit)

[`sos/`](sos/README.md) is **SolanaOS Kit**, a Lean package for writing on-chain Solana programs in Lean and proving them (SolanaOS is the public brand; Musebook is the provider; Clawd is the mascot), built on
MidTermDev's lean-solana-kit v0.1.0 (Apache-2.0, attribution in `sos/NOTICE`). It adds a Lean model of the programs
those programs call (System, SPL Token, Token-2022, SPL Memo, Agave's signer rule) with the kit's CPI hypotheses
proven of it, System-transfer and Memo building blocks, a token-vault template proven end to end and tested in
LiteSVM, the `sos` CLI (`lsk` alias) with JSON proof status and a deployed-build hash check. See
[`sos/docs/sos.md`](sos/docs/sos.md) and [`sos/ASSUMPTIONS.md`](sos/ASSUMPTIONS.md). It is a separate Lake package
(`cd sos && lake build`); the client's own build is unchanged.

### Read-only PQ intent check

The [PQ intent CLI](demo/PQ-INTENT.md) verifies registry-bound ML-DSA-44 signatures off-chain; it does not sign or submit transactions.
