# SolanaOS — Agave mainnet validator (bare metal) — prepared, NOT deployed

Public name: **SolanaOS**. Website: https://clawdcompute.us (live; no solanaos subdomain exists).
Publish later with `scripts/publish_validator_info.sh` (refuses unless `CONFIRM_MAINNET=yes`).
The Fly app that hosts the research vote loop stays `musebook-validator`; DNS is unchanged.

Under Alpenglow (mainnet since epoch 1064, Oct 21 2026) a voting validator must
run an Agave-based client (cluster is on 4.4.2), replay every block, and send
BLS votes peer to peer. That cannot be done over RPC or on Fly. These files are
for one bare-metal host. Full plan, keys, costs and the DO-NOT-RUN command
sequence: `../../MAINNET-READINESS.md`.

| File | Purpose |
| --- | --- |
| `validator.sh` | SolanaOS start script; refuses to start if `/home/sol/KILL` exists |
| `validator-info.json` | On-chain profile: name SolanaOS, website https://clawdcompute.us; icon and keybase are TODO |
| `agave-validator.service` | systemd unit (`ConditionPathExists=!/home/sol/KILL`) |
| `21-agave-validator.conf` | sysctl tuning |
| `preflight.service` / `.timer` | read-only monitor every 10 min (`scripts/mainnet_preflight.py`): VAT funding, BLS key, withdrawer is cold, delinquency, spend cap |

Kill switch: `touch /home/sol/KILL && sudo systemctl stop agave-validator`.
Spend cap: by construction. VAT is pulled only from the vote account, so fund it
with exactly rent + 0.8 SOL per budgeted epoch; preflight FAILs if it holds more
than `--max-vat-epochs` worth.
