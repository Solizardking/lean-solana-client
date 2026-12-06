#!/bin/sh
# Entrypoint for the Fly vote loop. Keys arrive as Fly secrets:
#   LEAN_VALIDATOR_KEYPAIR  contents of lean-validator.json (JSON array of 64 bytes)
#   LEAN_VOTE_KEYPAIR       contents of lean-vote.json
#   HELIUS_RPC_URL          mainnet RPC URL (embeds the API key)
# They are written to tmpfs (0600), scrubbed from the environment, and never
# printed. Anything other than a clean exit is retried with backoff, then the
# machine stops (restart policy "no") so a human looks at it: fail closed.
set -eu
umask 077
: "${HELIUS_RPC_URL:?HELIUS_RPC_URL is not set (fly secrets set HELIUS_RPC_URL=...)}"
case "$HELIUS_RPC_URL" in *REPLACE_ME*|"") echo "HELIUS_RPC_URL is still the placeholder" >&2; exit 64;; esac
: "${LEAN_WALLETS_DIR:?}" "${LEAN_VOTE_STATE_DIR:?}"
mkdir -p "$LEAN_WALLETS_DIR" "$LEAN_VOTE_STATE_DIR"
chmod 700 "$LEAN_WALLETS_DIR" "$LEAN_VOTE_STATE_DIR"
if [ -n "${LEAN_VALIDATOR_KEYPAIR:-}" ] && [ -n "${LEAN_VOTE_KEYPAIR:-}" ]; then
  printf '%s' "$LEAN_VALIDATOR_KEYPAIR" > "$LEAN_WALLETS_DIR/lean-validator.json"
  printf '%s' "$LEAN_VOTE_KEYPAIR"      > "$LEAN_WALLETS_DIR/lean-vote.json"
  chmod 600 "$LEAN_WALLETS_DIR"/*.json
else
  echo "keypair secrets not set: only 'status' will work" >&2
fi
unset LEAN_VALIDATOR_KEYPAIR LEAN_VOTE_KEYPAIR
cd /app
if [ "${1:-}" = "status" ] || [ "${1:-}" = "init" ]; then exec python3 scripts/vote_loop.py "$@"; fi
# read-only status sidecar on :8080 (private network only; see deploy/vote/status_server.py)
(while :; do python3 /app/status_server.py >/dev/null 2>&1; sleep 2; done) &
fails=0
while :; do
  set +e; python3 scripts/vote_loop.py "$@"; rc=$?; set -e
  [ "$rc" -eq 0 ] && exit 0
  fails=$((fails + 1))
  echo "vote_loop exited $rc (consecutive failures: $fails)" >&2
  [ "$fails" -ge 10 ] && { echo "giving up; machine will stay stopped" >&2; exit "$rc"; }
  sleep 60
done
