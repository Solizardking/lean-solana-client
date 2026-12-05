# Lean vote loop on Fly (app `musebook-validator`) — not the SolanaOS mainnet validator

> **Mainnet status (2026-12-05): this loop cannot vote on mainnet.** Mainnet
> rejects `UpdateVoteState` since SIMD-0138 (epoch 656), and since Alpenglow
> (epoch 1064, Oct 21 2026) votes are BLS messages between validators, not
> transactions. `--live` now fails closed on any cluster where
> `getAgGenesisCert` is non-null, and `init --live` refuses to make the hot
> identity the withdrawer. Keep it as a dry-run research artifact. The real
> mainnet validator is **SolanaOS**, documented in `deploy/agave-mainnet/` +
> `MAINNET-READINESS.md`. This Fly app name and its DNS stay `musebook-validator`.
>
> New guards (all fail closed): kill switch (`/data/lean-vote-state/KILL` or
> `LEAN_VOTE_KILL=1`), genesis-hash check, cumulative spend cap
> (`LEAN_SPEND_CAP_LAMPORTS`, default 0.25 SOL, persisted in `spend.json`),
> `LEAN_MAX_SENDS_PER_HOUR` (200), identity floor
> (`LEAN_MIN_IDENTITY_LAMPORTS`, 0.05 SOL), single-instance flock, fsync'd
> tower written before each send. Tests: `tests/mainnet/test_vote_guards.py`.


Runs `scripts/vote_loop.py` + the Lean-built `out/lsc-vote` binary on one small
always-on Fly machine in the **8 Bit** org (slug `personal`). Votes go out over
the Helius RPC, so the app has **no public IP**. Background: `PHASE5-SLICE2.md`.

**Default = dry-run.** The image and `fly.toml` never arm anything: `--live` is
not in the default command and `LEAN_VOTE_LIVE` is not set. Nothing in this PR
deploys, sets secrets, or sends a transaction.

| Piece | Where |
| --- | --- |
| Lean binary | built from source in the image; byte-anchor tests (`run_vote`, `run_tower`, `run_init`, `run_switch`) run during the build and fail it on any mismatch |
| Keys | Fly secrets `LEAN_VALIDATOR_KEYPAIR`, `LEAN_VOTE_KEYPAIR` (the contents of `lean-validator.json`, `lean-vote.json`), written by `entrypoint.sh` to tmpfs `/dev/shm/lean-wallets` (0600), scrubbed from the env. Never in the image or repo. |
| RPC | Fly secret `HELIUS_RPC_URL` (placeholder: `https://mainnet.helius-rpc.com/?api-key=REPLACE_ME`). The entrypoint refuses to start while it is the placeholder. |
| Tower state | 1 GB volume `vote_state` at `/data/lean-vote-state` |
| Failure mode | any non-zero exit is retried 10x at 60 s, then the machine stays stopped (`restart policy = "no"`): fail closed |

**Exactly one machine.** Two machines voting with one identity would equivocate.
Always deploy with `--ha=false` and never scale above 1.

Cost (Fly list prices, iad): shared-cpu-1x 512 MB $3.69/mo + 1 GB volume $0.15/mo
+ negligible RPC egress (~$0.02/GB) = **about $3.85/month**. Vote fees are separate
(5,000 lamports per vote; see the funding table in `PHASE5-SLICE2.md`).

## DEPLOY (each numbered gate needs the owner's explicit go-ahead)

```sh
export FLY_API_TOKEN="$(cat ~/.secrets/fly_token)"      # 8 Bit org token; never print it
cd lean-solana-client && git checkout master && git pull
```

1. **Create app + stage secrets (nothing runs yet).**
   ```sh
   fly apps create musebook-validator --org personal
   fly secrets set --stage -a musebook-validator \
     HELIUS_RPC_URL='https://mainnet.helius-rpc.com/?api-key=<KEY>' \
     LEAN_VALIDATOR_KEYPAIR="$(cat ~/.vulcan/wallets/lean-validator.json)" \
     LEAN_VOTE_KEYPAIR="$(cat ~/.vulcan/wallets/lean-vote.json)"
   ```
2. **Deploy in dry-run** (builds the binary, creates the `vote_state` volume on first deploy):
   ```sh
   fly deploy . --config deploy/vote/fly.toml --ha=false
   fly logs -a musebook-validator
   fly ssh console -a musebook-validator -C "python3 scripts/vote_loop.py status"
   ```
   Before funding: identity balance 0, vote account NOT CREATED, and the loop logs
   "vote account not created yet; skipping". Nothing is sent.
3. **Fund** the identity `8iFRYZ4HFy8ehaSSNDz5ADob2hjWMUsLg62aQysU52m9` with 2.05 SOL
   (the owner's transfer). Re-run `status` to see the balance.
4. **`init --live`** (creates + initializes the vote account on mainnet; spends ~0.027 SOL rent):
   ```sh
   fly ssh console -a musebook-validator -C "env LEAN_VOTE_LIVE=1 python3 scripts/vote_loop.py init --live"
   ```
5. **Stake** (separate call, protocol minimum 1 SOL; the owner names the amount).
   Not automated in `vote_loop.py` yet.
6. **`run --live`**: add `[experimental] cmd = ["run","--loop","1000000","--sleep","20","--live"]`
   to `deploy/vote/fly.toml`, then
   ```sh
   fly secrets set -a musebook-validator LEAN_VOTE_LIVE=1     # redeploys with the new env
   fly deploy . --config deploy/vote/fly.toml --ha=false
   ```
   To disarm: `fly secrets unset -a musebook-validator LEAN_VOTE_LIVE` (or `fly machine stop`).

Back up `lean-validator.json` / `lean-vote.json` somewhere other than the box before
funding: they control the identity (fee payer, voter, **withdrawer**) and the Fly
secret copies are not a backup you can read back.
