#!/usr/bin/env bash
# Publish the SolanaOS validator-info account on mainnet.
#
# ⚠️  DO NOT RUN until the dev says go. This script sends a mainnet
# transaction only when CONFIRM_MAINNET=yes AND the kill switch is off
# AND the estimated cost fits the spend cap and identity floor.
#
# Usage (cost estimate only — the default, sends nothing):
#   ./scripts/publish_validator_info.sh
#
# Usage (still refuses unless every guard passes):
#   IDENTITY_KEYPAIR=/path/to/validator-keypair.json CONFIRM_MAINNET=yes \
#     ./scripts/publish_validator_info.sh
#
# Env:
#   IDENTITY_KEYPAIR   path to the identity keypair (required to send; never printed as contents)
#   VALIDATOR_INFO_JSON  defaults to deploy/agave-mainnet/validator-info.json
#   PREFLIGHT_RPC_URL / HELIUS_RPC_URL / RPC_URL   RPC (URL is never printed)
#   LEAN_VOTE_STATE_DIR, LEAN_KILL_FILE, LEAN_VOTE_KILL, LEAN_SPEND_CAP_LAMPORTS,
#   LEAN_MIN_IDENTITY_LAMPORTS, /home/sol/KILL     same guards as vote_loop.py
#   INFO_PUBKEY        optional; update an existing info account instead of creating one
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/.." && pwd)
CONFIG=${VALIDATOR_INFO_JSON:-"$ROOT/deploy/agave-mainnet/validator-info.json"}
STATE_DIR=${LEAN_VOTE_STATE_DIR:-$HOME/.vulcan/lean-vote-state}
KILL_FILE=${LEAN_KILL_FILE:-"$STATE_DIR/KILL"}
SPEND_CAP=${LEAN_SPEND_CAP_LAMPORTS:-250000000}
FLOOR=${LEAN_MIN_IDENTITY_LAMPORTS:-50000000}
# Agave v4.4.2 cli/src/validator_info.rs: data_len = MAX_VALIDATOR_INFO (576)
# + bincode size of ConfigKeys with 2 keys (u64 len + 2*(32+1) = 74) = 650.
INFO_ACCOUNT_BYTES=650
FEE_PER_SIG=5000

die() { echo "REFUSED: $*" >&2; exit 64; }

[ -f "$CONFIG" ] || die "config not found: $CONFIG"

# Kill switch: any of these engages it. Never send.
if [ "${LEAN_VOTE_KILL:-}" = 1 ] || [ -e "$KILL_FILE" ] || [ -e /home/sol/KILL ]; then
  die "kill switch engaged ($KILL_FILE or /home/sol/KILL or LEAN_VOTE_KILL=1)"
fi

# Estimate rent + fee over RPC. The RPC URL is never printed (it may embed a key).
# shellcheck disable=SC2016
COST_JSON=$(INFO_ACCOUNT_BYTES="$INFO_ACCOUNT_BYTES" FEE_PER_SIG="$FEE_PER_SIG" \
  IDENTITY_KEYPAIR="${IDENTITY_KEYPAIR:-}" STATE_DIR="$STATE_DIR" \
  SPEND_CAP="$SPEND_CAP" FLOOR="$FLOOR" \
  python3 - <<'PY'
import json, os, sys, urllib.request

bytes_ = int(os.environ["INFO_ACCOUNT_BYTES"])
fee_sig = int(os.environ["FEE_PER_SIG"])
# First publish signs with identity + a new info keypair (2 sigs). An update is 1.
sigs = 1 if os.environ.get("INFO_PUBKEY") else 2
url = os.environ.get("PREFLIGHT_RPC_URL") or os.environ.get("HELIUS_RPC_URL") \
    or os.environ.get("RPC_URL") or "https://api.mainnet-beta.solana.com"

def rpc(m, p=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p or []}).encode()
    req = urllib.request.Request(url, body, {"content-type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=45) as r:
            j = json.loads(r.read())
    except Exception as e:
        print("RPC %s failed: %s" % (m, type(e).__name__), file=sys.stderr)
        sys.exit(2)
    if "error" in j:
        print("RPC %s error: %s" % (m, j["error"].get("message")), file=sys.stderr)
        sys.exit(2)
    return j["result"]

def val(x):
    return x["value"] if isinstance(x, dict) and "value" in x else x

rent = int(rpc("getMinimumBalanceForRentExemption", [bytes_]))
fees = sigs * fee_sig
total = rent + fees
spent = 0
sp_path = os.path.join(os.environ["STATE_DIR"], "spend.json")
try:
    spent = int(json.load(open(sp_path)).get("lamports", 0))
except (OSError, ValueError, json.JSONDecodeError):
    pass
out = {
    "account_bytes": bytes_, "rent_lamports": rent, "signatures": sigs,
    "fee_lamports": fees, "total_lamports": total,
    "already_spent_lamports": spent,
    "spend_cap_lamports": int(os.environ["SPEND_CAP"]),
    "identity_floor_lamports": int(os.environ["FLOOR"]),
}
kp = os.environ.get("IDENTITY_KEYPAIR") or ""
if kp:
    # Pubkey only, via solana-keygen — never print or load the secret.
    import subprocess
    p = subprocess.run(["solana-keygen", "pubkey", kp], capture_output=True, text=True)
    if p.returncode == 0:
        pub = p.stdout.strip()
        bal = val(rpc("getBalance", [pub]))
        out["identity_balance_lamports"] = int(bal)
        out["identity_pubkey"] = pub
print(json.dumps(out))
PY
) || die "could not estimate cost (RPC failed)"

python3 - "$COST_JSON" "$CONFIG" <<'PY'
import json, sys
cost, cfg = json.loads(sys.argv[1]), json.load(open(sys.argv[2]))
print("SolanaOS validator-info publish — cost estimate (read-only, nothing sent)")
print("  name:              %s" % cfg.get("name"))
print("  website:           %s" % cfg.get("website"))
print("  details:           %s" % cfg.get("details"))
print("  iconUrl:           %s" % (cfg.get("iconUrl") or "TODO (not passed)"))
print("  keybaseUsername:   %s" % (cfg.get("keybaseUsername") or "TODO / unset (Keybase is sunset)"))
print("  account size:      %d bytes (Agave v4.4.2: MAX_VALIDATOR_INFO 576 + ConfigKeys 74)"
      % cost["account_bytes"])
print("  rent-exempt min:   %d lamports (%.8f SOL)" % (cost["rent_lamports"], cost["rent_lamports"]/1e9))
print("  tx fee:            %d lamports (%d signature(s), recoverable=no)"
      % (cost["fee_lamports"], cost["signatures"]))
print("  estimated total:   %d lamports (%.8f SOL)" % (cost["total_lamports"], cost["total_lamports"]/1e9))
print("  of which rent is recoverable if the info account is later closed.")
if "identity_pubkey" in cost:
    print("  identity:          %s" % cost["identity_pubkey"])
    print("  identity balance:  %d lamports (%.8f SOL)"
          % (cost["identity_balance_lamports"], cost["identity_balance_lamports"]/1e9))
print("  spend so far:      %d / cap %d lamports"
      % (cost["already_spent_lamports"], cost["spend_cap_lamports"]))
PY

COST_JSON="$COST_JSON" python3 -c 'import json,os,sys
c=json.loads(os.environ["COST_JSON"])
cap=c["spend_cap_lamports"]; spent=c["already_spent_lamports"]; need=c["total_lamports"]
if spent+need>cap:
    sys.stderr.write("REFUSED: spend cap: %d spent + %d estimate > cap %d\n"%(spent,need,cap)); sys.exit(64)
if "identity_balance_lamports" in c and c["identity_balance_lamports"]-need < c["identity_floor_lamports"]:
    sys.stderr.write("REFUSED: identity balance would fall below floor %d\n"%c["identity_floor_lamports"]); sys.exit(64)
'

if [ "${CONFIRM_MAINNET:-}" != "yes" ]; then
  echo "Not sending: set CONFIRM_MAINNET=yes after the dev says go. (and IDENTITY_KEYPAIR=/path/to/identity.json)"
  exit 0
fi

[ -n "${IDENTITY_KEYPAIR:-}" ] || die "IDENTITY_KEYPAIR is not set"
[ -f "$IDENTITY_KEYPAIR" ] || die "IDENTITY_KEYPAIR is not a file"
# Re-check kill switch immediately before send.
if [ "${LEAN_VOTE_KILL:-}" = 1 ] || [ -e "$KILL_FILE" ] || [ -e /home/sol/KILL ]; then
  die "kill switch engaged at send time"
fi

NAME=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["name"])' "$CONFIG")
WEBSITE=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["website"])' "$CONFIG")
DETAILS=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["details"])' "$CONFIG")
ICON=$(python3 -c 'import json,sys; v=json.load(open(sys.argv[1])).get("iconUrl"); print(v or "")' "$CONFIG")
# Deliberately no --keybase: the field is TODO / sunset.
ARGS=(validator-info publish --keypair "$IDENTITY_KEYPAIR" -um
      -w "$WEBSITE" -d "$DETAILS" --output json)
[ -n "$ICON" ] && ARGS+=(-i "$ICON")
[ -n "${INFO_PUBKEY:-}" ] && ARGS+=(-p "$INFO_PUBKEY")
ARGS+=("$NAME")

echo "Sending: solana validator-info publish <IDENTITY_KEYPAIR> -um -w ... -d ... \"$NAME\""
# Do not echo the key path's contents. The path itself is operational, not a secret.
solana "${ARGS[@]}"
# Record spend against the cap (best-effort; the chain is the source of truth).
COST_JSON="$COST_JSON" STATE_DIR="$STATE_DIR" python3 - <<'PY'
import json, os
os.makedirs(os.environ["STATE_DIR"], mode=0o700, exist_ok=True)
path = os.path.join(os.environ["STATE_DIR"], "spend.json")
try:
    sp = json.load(open(path))
except (OSError, json.JSONDecodeError):
    sp = {"lamports": 0, "sends": []}
need = json.loads(os.environ["COST_JSON"])["total_lamports"]
sp["lamports"] = int(sp.get("lamports", 0)) + need
tmp = path + ".tmp"
with open(tmp, "w") as f:
    json.dump(sp, f)
os.replace(tmp, path)
PY
