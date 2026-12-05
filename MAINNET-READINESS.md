# Mainnet readiness: SolanaOS

Prepared 2026-12-05, 1 AM ET. Read-only investigation. **No transaction was
sent, no account was created or funded, nothing was redeployed or restarted.**
All chain figures below were read live from mainnet RPC that night. Re-run
`scripts/mainnet_preflight.py` before acting; it recomputes every number.

Budget: **2.05 SOL total**, set by the dev.

## TL;DR

1. **The current Fly vote loop cannot take part in mainnet consensus.**
   (The Fly app name stays `musebook-validator`; DNS is unchanged. The
   validator's public name is **SolanaOS**.)
   It's a Python loop over RPC that builds `UpdateVoteState` *transactions*.
   Mainnet has rejected that instruction since SIMD-0138 (epoch 656). Since
   **Alpenglow went live on Oct 21, 2026 (epoch 1064)**, votes aren't
   transactions at all. They're BLS-signed messages that validators send
   straight to each other after replaying the block. If the loop were armed,
   it would only burn fees. It now fails closed instead.
2. Voting on mainnet today means running an **Agave-based client (the cluster
   runs 4.4.2) on bare metal**, about $780–1,340/month, plus a **0.8 SOL VAT per
   epoch** (one epoch is about 26 h, so roughly 0.74 SOL a day, about 270 SOL a
   year). Fly can't host it.
3. **2.05 SOL buys exactly one verified voting epoch** with the protocol-minimum
   1 SOL stake. About 0.80 SOL is burned and about 1.02 SOL comes back after
   exit. It proves participation through on-chain vote credits. It earns
   nothing useful: about 0.00016 SOL in rewards and effectively zero leader slots.
4. The cheapest *useful* path is **non-voting participation, which costs 0 SOL**:
   an unstaked Agave observer/RPC node, or the Lean gossip capture on a host with
   its own public IP, feeding `lean_compare_agave` with live blocks. Run a
   testnet validator if SFDP is the long-term goal.

## Fastest path to one voting epoch

The dev asked to vote now for 0.8 SOL. 0.8 SOL is only the VAT (the admission
ticket). A complete one-epoch run still needs the 1 SOL minimum stake, rent and
fees, which the 2.05 SOL budget already covers (section 3). About 0.80 SOL is
burned; about 1.04 SOL comes back after exit. You cannot vote in the *next*
epoch (1106): admission for epoch N is decided at the start of epoch N−1, and
epoch 1105 has already started.

Timeline, from a live `getEpochInfo` + `getRecentPerformanceSamples`.
`scripts/mainnet_preflight.py` prints a fresh `next_epoch_eta_america_new_york`;
use that over the snapshot below. Snapshot at **12:58 AM America/New_York (EST)
on Saturday, Dec 5, 2026**: epoch **1105**, about 7.4 h left, slots ~214 ms,
epoch length ~25.6 h.

| | When (America/New_York) |
| --- | --- |
| Epoch 1106 starts | **Saturday, Dec 5, 2026, about 8:21 AM EST** — deadline: vote account created, BLS registered, vote account funded with rent + 0.82 SOL, 1 SOL delegated, SolanaOS node caught up. VAT 0.8 is charged here and pays for epoch 1107. Stake becomes active. |
| Epoch 1107 starts — **voting begins** | **Sunday, Dec 6, 2026, about 9:57 AM EST** (8:21 AM + one ~25.6 h epoch) |
| Epoch 1107 ends — voting window closes | **Monday, Dec 7, 2026, about 11:33 AM EST** |

If the Saturday ~8:21 AM deadline is missed, the next admission is the 1106→1107
boundary (Sunday ~9:57 AM), and voting slips to epoch 1108 (Monday ~11:33 AM).

Steps (DO NOT RUN until the dev says go; no box is being rented from here):

1. Rent the Cherry Servers mainnet Agave SKU hourly (EPYC 9254P, 384 GB, ~$1.43/h, about $145 for a ~4-day window). Install Agave 4.4.2, apply `deploy/agave-mainnet/21-agave-validator.conf`, start **non-voting** (drop `--vote-account` in `validator.sh`) and wait for `solana catchup` to hold. This is the long pole — start it first, in parallel with everything else.
2. Dev transfers 2.05 SOL to the identity.
3. Create the vote account with a **cold** authorized withdrawer, register the BLS pubkey, publish the SolanaOS validator-info (section 5, steps 2–4).
4. Fund the vote account with 0.82 SOL and delegate 1 SOL of stake *before* ~8:21 AM Saturday.
5. Restart with `--vote-account`. `mainnet_preflight.py` must be all PASS. The node votes during epoch 1107.

Kill switch remains `touch /home/sol/KILL && sudo systemctl stop agave-validator`. The vote-account balance is the VAT spend cap: never fund more than rent + 0.82 SOL.

## 1. What this "validator" actually is

| | Fly vote loop today (app: `musebook-validator`) | SolanaOS (real mainnet validator, Alpenglow) |
| --- | --- | --- |
| Software | `scripts/vote_loop.py` + Lean-built `lsc-vote` (signs a vote tx) | Agave / Jito-Solana / Harmonic Salsa 4.4.x (Firedancer ≥ 26.10.6 is also accepted by SFDP) |
| Block data | none; trusts RPC `SlotHashes` | Turbine shreds, repair, full replay of every block |
| Ledger / accounts | none (1 GB volume holds `tower.json`) | accounts DB (~1 TB+ NVMe), ledger (1 TB+), snapshots (500 GB+) |
| Gossip / TPU / Turbine | none (no public IP) | all, on UDP/TCP 8000-8030, public IPv4, no NAT |
| Voting | ed25519 `UpdateVoteState` tx over RPC (**rejected since epoch 656**) | Votor: BLS notarize/finalize/skip votes sent peer to peer, aggregated into certificates |
| Vote cost | 5,000 lamports per tx (moot) | **0.8 SOL/epoch VAT** from the vote account, burned |
| Hardware | shared-cpu-1x, 512 MB | 12–32 cores ≥ 2.8 GHz with SHA/AVX2, 256–768 GB ECC RAM, 3× NVMe, 2 Gbps min / 10 Gbps recommended |

Live facts (2026-12-05): genesis `5eykt4Us…N9d`. `getAgGenesisCert` returns
slot 459,652,999, so the cluster is on Alpenglow. Epoch 1105, slots about
215 ms, epochs about 25.9 h. 673 vote accounts, under the 2,000 VAT cap, so
even 1 SOL of stake is admitted. Minimum delegation is 1 SOL. The current
on-chain state of our keys: identity `8iFRYZ4H…52m9` holds **0 SOL**, and
vote account `5Ro2MvJR…vHRf` has **not been created**.

What the Lean work *does* give us on mainnet: verified sBPF semantics,
differential testing against Agave (1,800/1,800 cases), Tower/vote encoding
proofs, and an MCP surface. That makes it a verification layer that sits beside
a real validator. It doesn't replace one. A Lean client that votes under
Alpenglow would need BLS12-381, Votor certificates, Turbine/repair, full SVM
replay and an accounts DB. That's a research program measured in months, not
a config change.

## 2. Gap list

| # | Gap | Severity |
| --- | --- | --- |
| G1 | Vote loop sends `UpdateVoteState` txs: rejected on mainnet (SIMD-0138) and obsolete under Alpenglow | **Blocker** (now guarded: fails closed) |
| G2 | No block replay, ledger, accounts DB, gossip, Turbine or BLS voting: not a validator | **Blocker** |
| G3 | Fly (1 GB volume, shared CPU, shared egress IP, Docker) can't host an Agave node | **Blocker** for voting |
| G4 | `init` makes the **hot identity the authorized withdrawer** (PHASE5-SLICE2.md) | **Critical** (now refused; use CLI with a cold withdrawer) |
| G5 | No BLS pubkey registration flow (SIMD-0387); without it, not admitted under VAT | **Blocker** (CLI step in section 4) |
| G6 | VAT funding model: the old design funds the identity for vote fees; VAT now comes from the vote account | **Critical** (budget redone in section 3) |
| G7 | `parse_vote_state` accepts only state version 1; new accounts are v4 (SIMD-0185) | High (loop is dry-run only; preflight uses jsonParsed) |
| G8 | Economics: about 270 SOL/yr VAT + hosting against about 5.5% yield on 1 SOL stake | High (needs a business decision) |
| G9 | SFDP ineligible: commission 100% (max 5%), no testnet node, no metrics reporting | Medium |
| G10 | No monitoring/alerting for delinquency or VAT balance | Medium (`mainnet_preflight.py` + systemd timer added) |
| G11 | Gossip capture can't receive cluster traffic on Fly (egress IP ≠ advertised) | Medium (another worker; same host fix) |
| G12 | Tower was written *after* send; not fsync'd; no single-instance lock | Medium (fixed: fsync'd, written before send, flock) |
| G13 | `VOTE_RENT_LAMPORTS` hard-coded at 27,076,800; live minimum is 19,761,200 | Low (excess stays in the account; documented) |

## 3. 2.05 SOL budget (live figures, 2026-12-05)

### The old plan, for comparison (do not use)
The vote loop at its 20 s cadence would send 4,320 vote txs a day, which is
0.0216 SOL/day. 2.05 SOL minus rent and a 0.05 floor would last about 91 days.
Voting every slot (about 400,900 slots/day at 215 ms) would cost about
2.0 SOL/day. **Both numbers are moot.** Every one of those transactions is
rejected (`InvalidInstructionData`). Preflight would catch most of them; any
that slipped through with `skipPreflight` would burn the fee for nothing.

### Option B: one verified voting epoch (fits in 2.05 SOL)

| Item | SOL | Fate |
| --- | --- | --- |
| Vote account rent-exempt minimum (3,762 B, `getMinimumBalanceForRentExemption`) | 0.0197612 | recoverable on close |
| Validator-info account rent (650 B; live rent-exempt min 3,952,240 lamports) + 2 sigs | 0.0039622 | rent recoverable if the info account is later closed; 0.00001 fee burned |
| VAT for one epoch | 0.8000000 | **burned** |
| VAT rounding buffer in the vote account (keeps it < 2 VATs) | 0.0200000 | recoverable |
| Stake delegation (protocol minimum) | 1.0000000 | recoverable after deactivation |
| Stake account rent (200 B) | 0.0016662 | recoverable |
| Identity rent floor (0 B) | 0.0006502 | stays on identity |
| Tx fees, about 14 signatures over setup + exit, at 5,000 lamports each | 0.0000700 | burned |
| Priority-fee allowance | 0.0010000 | burned (upper bound) |
| **Total committed** | **1.8471098** | |
| **Left on identity** | **0.2028902** | reserve, not enough for a 2nd epoch (needs 0.8) |

* **Covers:** exactly **1 epoch (about 26 h) of voting**. VAT is charged at
  the start of epoch N+1 for participation in N+2, so the wall-clock run is
  about 3–4 epochs, roughly 4 days, from setup to stake withdrawn.
* **Net cost:** about **0.80 SOL burned**. About 1.04 SOL comes back after
  exit; the vote account can only be closed after two epochs with no credits.
* **Earns:** about 0.00016 SOL in inflation rewards. 1 SOL is about 2.4×10⁻⁹ of
  the 420.4 M SOL staked, so expected leader slots per epoch are about 0.001.
* **Value:** on-chain `epochCredits` prove the node really voted. No financial
  value.
* **Delinquency risk:** if the node isn't caught up when epoch N+2 starts, the
  0.8 SOL is burned for nothing. Start the node at least 12 h before.
* **Hosting for the window:** an hourly bare-metal box, for example Cherry
  Servers EPYC 9254P/384 GB at $1.43/h × about 100 h ≈ **$145**, or Teraswitch
  hourly. Off-chain cost.
* **Hard cap:** VAT is pulled only from the vote account, so its balance *is*
  the cap. Fund rent + 0.8 + 0.02 and no second epoch can be charged.
  `mainnet_preflight.py --max-vat-epochs 1` FAILs if it ever holds more.

### Option A: non-voting participation, about 0 SOL (recommended first)
* An unstaked Agave 4.4.2 node (observer/private RPC) on the same bare-metal
  class. **0 SOL**: no vote account, no VAT, no stake. It replays mainnet for
  real and gives the Lean tools (`lean_compare_agave`, gossip, dashboard) live
  blocks and accounts to verify against. It also proves the box can stay
  caught up, which you need before ever paying a VAT. Cost: hosting only.
* The Lean gossip capture on any host with its own public IP (another worker
  is fixing that). 0 SOL. Note: Hetzner's terms restrict blockchain nodes; a
  capture-only box is a grey area, so check before using it.
* **Testnet validator** (SFDP prerequisite: baseline in 5 of the last 10
  testnet epochs): Latitude f4.metal.medium, about $389/mo. Testnet SOL, no
  mainnet spend.

### What 2.05 SOL can't do
It can't sustain voting: about 0.74 SOL/day of VAT. It can't earn rewards
worth anything. Break-even at 100% commission and about 5.5% yield needs
roughly **8,000–10,000 SOL** of stake to cover VAT plus about $1,000/mo of
hosting at the current SOL price (about $57). It can't qualify for SFDP
vote-cost help.

## 4. Key plan

| Key | Type | Lives | Hot/cold | Used for |
| --- | --- | --- | --- | --- |
| Identity `validator-keypair.json` | ed25519 | validator host `/home/sol/keys` (0600), plus one offline backup | **hot** | node identity, gossip, fee payer, authorized voter; the BLS key is derived from it |
| Vote account keypair | ed25519 | cold storage after creation; only the **pubkey** goes on the server | cold | address only (signs once at create) |
| **Authorized withdrawer** | ed25519 (Ledger `usb://ledger?key=0` preferred) | **never on any server or the box**: hardware wallet, or an air-gapped machine + paper seed | **cold** | withdraw from the vote account, change commission/collectors, rotate authorities |
| Stake authority + stake withdraw authority | same cold key as the withdrawer (or a second Ledger account) | cold | cold | delegate / deactivate / withdraw stake |
| Funding wallet | dev's own wallet. **Not** `J82YD5pP…` (untouched) | dev | dev | the single 2.05 SOL transfer |

The existing keys `8iFRYZ4H…` / `5Ro2MvJR…` have been Fly secrets and box files,
so treat them as **hot**. That's fine for identity and vote address, which can
be reused, but **never as the withdrawer**. Rotation: identity via
`solana vote-update-validator <VOTE> <NEW_ID> <WITHDRAWER>`, then
`agave-validator set-identity`. Voter via `vote-authorize-voter-checked`, which
re-registers BLS and takes effect next epoch. Withdrawer via
`vote-authorize-withdrawer-checked`, signed cold.

Generate (offline machine, **DO NOT RUN until go**):
```sh
solana-keygen new --no-bip39-passphrase -o validator-keypair.json   # or reuse lean-validator.json
solana-keygen new --no-bip39-passphrase -o vote-account-keypair.json # or reuse lean-vote.json
solana-keygen pubkey usb://ledger?key=0      # WITHDRAWER_PUBKEY (Ledger), or:
solana-keygen new -o withdrawer.json         # air-gapped only; write the seed on paper; never copy online
solana-keygen bls_pubkey validator-keypair.json   # preview the BLS key (CLI >= 4.1)
solana-keygen pubkey vote-account-keypair.json > vote-account.pubkey
```

## 5. Going live: Option B command sequence. ⚠️ DO NOT RUN until the dev says go

`ID=validator-keypair.json VOTE=vote-account-keypair.json W=<WITHDRAWER_PUBKEY>`
(Ledger signers: `usb://ledger?key=0`). Run with `-um` (mainnet). Costs are
cumulative against 2.05 SOL.

| # | When | Command | SOL |
| --- | --- | --- | --- |
| 0 | Day 0 | Rent the bare-metal host, install Agave **v4.4.2**, apply `deploy/agave-mainnet/21-agave-validator.conf`, start **non-voting** (drop `--vote-account`), wait for `solana catchup` to hold | 0 |
| 1 | Day 0 | Dev transfers **2.05 SOL** → identity (dev's wallet, dev's action) | 2.05 in |
| 2 | Day 0 | `solana create-vote-account $VOTE $ID $W --fee-payer $ID` (VoteInitV2 auto-detected; defaults to 100% commission) | −0.0197712 |
| 3 | Day 0 | `IDENTITY_KEYPAIR=$ID CONFIRM_MAINNET=yes ./scripts/publish_validator_info.sh` — publishes the on-chain name **SolanaOS** (website https://clawdcompute.us). Refuses unless `CONFIRM_MAINNET=yes`. Estimated **0.00396224 SOL** (3,952,240 lamports rent for a 650-byte config account + 10,000 lamports for 2 signatures; live `getMinimumBalanceForRentExemption`). | −0.0039622 |
| 4 | Day 0 | `solana vote-authorize-voter-checked <VOTE_PK> $ID $ID --fee-payer $ID` (registers the BLS pubkey) | −0.000005 |
| 5 | Day 0 | `solana vote-account <VOTE_PK> \| grep "BLS Public Key"` (must print; read-only) | 0 |
| 6 | Epoch N, > 1 h before boundary | `solana transfer <VOTE_PK> 0.82 --from $ID --fee-payer $ID` (VAT + buffer; **cap: never more**) | −0.820005 |
| 7 | Epoch N | `solana-keygen new -o stake.json --no-bip39-passphrase` then `solana create-stake-account stake.json 1.0016662 --from $ID --stake-authority $W --withdraw-authority $W --fee-payer $ID` | −1.0016762 |
| 8 | Epoch N | `solana delegate-stake stake.json <VOTE_PK> --stake-authority usb://ledger?key=0 --fee-payer $ID` | −0.00001 |
| 9 | Epoch N | Restart with `deploy/agave-mainnet/validator.sh` (adds `--vote-account`); `python3 scripts/mainnet_preflight.py --identity … --vote … --withdrawer $W` must be all PASS | 0 |
| — | N→N+1 boundary | VAT 0.8 deducted automatically; stake becomes active | (−0.8 burned) |
| — | Epoch N+2 | Node votes about 26 h; watch `epochCredits`, `solana validators \| grep <ID>` | 0 |
| 11 | Epoch N+2 | `solana deactivate-stake stake.json --stake-authority usb://ledger?key=0` | −0.00001 |
| 12 | ≥ N+3 | `solana withdraw-stake stake.json <DEV_WALLET> ALL --withdraw-authority usb://ledger?key=0` | +1.0016662 back |
| 13 | ≥ N+4 | Stop the node; `solana close-vote-account <VOTE_PK> <DEV_WALLET> --authorized-withdrawer usb://ledger?key=0` | +about 0.0398 back |

After step 5 the vote account holds rent + 0.82 < rent + 1.6. That allows one
VAT, never two: that's the hard spend cap. Kill switch at any point:
`touch /home/sol/KILL && sudo systemctl stop agave-validator`. With no running
node, you lose the epoch's credits; nothing else is at risk. The vote loop on
Fly stays dry-run and is irrelevant to this path.

## 6. Config changes on this branch (`feat/mainnet-readiness`)

* `scripts/vote_loop.py` guards, all fail closed and active only on `--live`.
  Dry-run behavior is unchanged.
  * **protocol guard**: refuses to send if `getAgGenesisCert` ≠ null (Alpenglow) or is unknown
  * **genesis guard**: RPC genesis must equal `LEAN_EXPECTED_GENESIS` (default: mainnet)
  * **kill switch**: `$LEAN_VOTE_STATE_DIR/KILL` or `LEAN_VOTE_KILL=1`
  * **hard spend cap**: `LEAN_SPEND_CAP_LAMPORTS` (default 250,000,000 = 0.25 SOL), cumulative across restarts (`spend.json`)
  * **identity floor**: `LEAN_MIN_IDENTITY_LAMPORTS` (default 0.05 SOL); refuses any send that would cross it
  * **rate limit**: `LEAN_MAX_SENDS_PER_HOUR` (default 200)
  * **lockout-safe tower**: fsync'd + dir-fsync'd, persisted *before* the send
  * **single instance**: flock on `vote-loop.lock` (no double voting / equivocation)
  * **cold withdrawer**: `init --live` refuses, because the Lean init makes identity the withdrawer
  * `status` prints consensus mode, spend so far and kill-switch state (the status sidecar picks these up)
* `tests/mainnet/test_vote_guards.py`: 10/10 offline guard tests.
* `scripts/mainnet_preflight.py`: read-only checks plus the live budget calculator (also the monitor).
* `deploy/agave-mainnet/`: start script, systemd unit with a kill-switch condition, sysctl, preflight timer, `validator-info.json` (public name **SolanaOS**, website https://clawdcompute.us).
* `scripts/publish_validator_info.sh`: do-not-run wrapper for `solana validator-info publish`; refuses unless `CONFIRM_MAINNET=yes`; prints a live rent+fee estimate; honors the spend cap and kill switch.
* `deploy/vote/README.md`: mainnet-status banner.

Nothing here is deployed. The running Fly machine is untouched.

## 7. Hosting (only if the dev picks voting or an observer node)

| Provider | Box | Monthly | Notes |
| --- | --- | --- | --- |
| Cherry Servers | EPYC 9254P 24c, 384 GB DDR5, 2×1 TB + 2×4 TB NVMe, 10 Gbps | **$779–832** ($1.13–1.43/h) | Solana-specific SKUs, hourly; best for the Option B window |
| Teraswitch | EPYC 9254 24c from $460 + RAM/NVMe options; Turin 9275F $1,137 | about $700–1,140 configured | hourly, no contract |
| Latitude.sh | f4.metal.large 9275F 24c, 768 GB, 2×100 Gbps | $1,341 | top-tier mainnet SKU; testnet box $389 |

Recommendation: **Cherry Servers mainnet Agave SKU**, hourly for Option B or the
observer node, monthly if voting continues. Fly stays for the front end, MCP and
status sidecars.

## 8. Decisions for the dev

1. Option A (0 SOL observer, hosting only), Option B (one voting epoch: 0.80 SOL burned, about $145 hosting), or both in sequence (A, then B on the same box).
2. Withdrawer: Ledger (recommended) or an air-gapped paper key.
3. Reuse `8iFRYZ4H…`/`5Ro2MvJR…` as identity/vote address, or generate fresh ones.
4. Commission: 100% (the default, fine for a self-staked proof run) or ≤ 5% if SFDP is a goal.
5. Whether to retire the Fly vote loop (it can't vote) or keep it as a dry-run demo.

Sources: SIMD-0138, SIMD-0185, SIMD-0326/0357/0387; solana.com/upgrades/alpenglow
and /bls-pubkey-vat (Nov 2026); docs.anza.xyz requirements and vote-account
guide; solana.org delegation criteria (epoch 1103); provider pricing pages
(Dec 2026); live mainnet RPC.
