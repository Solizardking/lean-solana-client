#!/usr/bin/env bash
# SolanaOS — mainnet Agave voting validator start script (bare metal, NOT Fly, NOT Docker).
# Public name: SolanaOS (deploy/agave-mainnet/validator-info.json). Fly app name stays musebook-validator.
# DO NOT START until the dev says go. See MAINNET-READINESS.md section 4.
# Verify every flag with `agave-validator --help` on the pinned release first;
# flags change between releases. Cluster runs 4.4.2 (2026-12-05); SFDP requires >= 4.4.2.
set -euo pipefail
KILL=/home/sol/KILL          # kill switch: touch it and this script refuses to start
[ -e "$KILL" ] && { echo "kill switch $KILL present; not starting" >&2; exit 64; }
# Hot keys only. The authorized WITHDRAWER is never on this machine.
IDENTITY=/home/sol/keys/validator-keypair.json        # identity = authorized voter (BLS derived from it)
VOTE_PUBKEY=$(cat /home/sol/keys/vote-account.pubkey)  # pubkey only; the vote-account keypair stays cold
exec agave-validator \
  --identity "$IDENTITY" \
  --vote-account "$VOTE_PUBKEY" \
  --authorized-voter "$IDENTITY" \
  --known-validator 7Np41oeYqPefeNQEHSv1UDhYrehxin3NStELsSKCT4K2 \
  --known-validator GdnSyH3YtwcxFvQrVVJMm1JhTS4QVX7MFsX56uJLUfiZ \
  --known-validator DE1bawNcRJB9rVm3buyMVfr8mBEoyyu73NBovf2oXJsJ \
  --known-validator CakcnaRDHka2gXyfbEd2d3xsvkJkqsLw2akB3zsN1D2S \
  --only-known-rpc \
  --expected-genesis-hash 5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d \
  --entrypoint entrypoint.mainnet-beta.solana.com:8001 \
  --entrypoint entrypoint2.mainnet-beta.solana.com:8001 \
  --entrypoint entrypoint3.mainnet-beta.solana.com:8001 \
  --entrypoint entrypoint4.mainnet-beta.solana.com:8001 \
  --entrypoint entrypoint5.mainnet-beta.solana.com:8001 \
  --ledger /mnt/ledger \
  --accounts /mnt/accounts \
  --snapshots /mnt/snapshots \
  --tower /mnt/ledger \
  --log /home/sol/agave-validator.log \
  --rpc-port 8899 --rpc-bind-address 127.0.0.1 --private-rpc \
  --dynamic-port-range 8000-8030 \
  --limit-ledger-size \
  --wal-recovery-mode skip_any_corrupted_record
# Notes:
# * --tower on persistent NVMe: the tower/consensus state must survive restarts.
# * Never run two processes with the same identity (equivocation). For failover use a
#   hot spare with a junk identity and `agave-validator set-identity` + tower transfer.
