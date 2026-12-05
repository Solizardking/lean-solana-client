#!/usr/bin/env python3
"""Read-only mainnet readiness + budget check for SolanaOS (Agave 4.4.x voting
validator under Alpenglow). Sends nothing, reads no secret, takes pubkeys only.

  python3 scripts/mainnet_preflight.py --identity <PK> --vote <PK> \
      [--withdrawer <COLD_PK>] [--budget-sol 2.05] [--max-vat-epochs 1] \
      [--min-identity-sol 0.01] [--json]

RPC: $PREFLIGHT_RPC_URL, else https://api.mainnet-beta.solana.com (the URL is
never printed, so a keyed URL is safe). Exit 0 = every check passed, 1 = a
FAIL, 2 = RPC trouble. Run it from cron/systemd as the monitor (see
deploy/agave-mainnet/README.md); a FAIL is the alert.
"""
import argparse, json, os, sys, urllib.request
from datetime import datetime, timedelta, timezone

MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
VAT_LAMPORTS = 800_000_000          # SIMD-0357 post-Alpenglow, per epoch
VOTE_ACCOUNT_BYTES = 3762
STAKE_ACCOUNT_BYTES = 200
MIN_DELEGATION_FALLBACK = 1_000_000_000
FEE = 5000
VOTING_SET_CAP = 2000
URL = os.environ.get("PREFLIGHT_RPC_URL", "https://api.mainnet-beta.solana.com")


def rpc(m, p=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": m,
                       "params": p or []}).encode()
    req = urllib.request.Request(URL, body, {"content-type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            j = json.loads(r.read())
    except Exception as e:  # never echo the URL
        print("RPC %s failed: %s" % (m, type(e).__name__)); sys.exit(2)
    if "error" in j:
        print("RPC %s error: %s" % (m, j["error"].get("message"))); sys.exit(2)
    return j["result"]


def val(x):
    return x["value"] if isinstance(x, dict) and "value" in x else x


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--identity", required=True)
    a.add_argument("--vote", required=True)
    a.add_argument("--withdrawer")
    a.add_argument("--budget-sol", type=float, default=2.05)
    a.add_argument("--max-vat-epochs", type=int, default=1)
    a.add_argument("--min-identity-sol", type=float, default=0.01)
    a.add_argument("--json", action="store_true")
    o = a.parse_args()
    out, fails = [], 0

    def check(ok, name, detail=""):
        nonlocal fails
        fails += not ok
        out.append({"check": name, "ok": bool(ok), "detail": detail})

    gh = rpc("getGenesisHash")
    check(gh == MAINNET_GENESIS, "cluster is mainnet-beta", gh)
    cert = rpc("getAgGenesisCert")
    check(cert is not None, "Alpenglow active (votes are BLS messages, not txs)",
          "genesis slot %s" % (cert or {}).get("block", {}).get("slot"))
    ver = rpc("getVersion")["solana-core"]
    ep = rpc("getEpochInfo")
    perf = rpc("getRecentPerformanceSamples", [5])
    slot_s = sum(x["samplePeriodSecs"] for x in perf) / max(1, sum(x["numSlots"] for x in perf))
    epoch_h = ep["slotsInEpoch"] * slot_s / 3600
    left_h = (ep["slotsInEpoch"] - ep["slotIndex"]) * slot_s / 3600
    vote_rent = rpc("getMinimumBalanceForRentExemption", [VOTE_ACCOUNT_BYTES])
    stake_rent = rpc("getMinimumBalanceForRentExemption", [STAKE_ACCOUNT_BYTES])
    id_rent = rpc("getMinimumBalanceForRentExemption", [0])
    try:
        min_del = val(rpc("getStakeMinimumDelegation"))
    except SystemExit:
        min_del = MIN_DELEGATION_FALLBACK
    va = rpc("getVoteAccounts")
    n_voters = len(va["current"]) + len(va["delinquent"])
    check(n_voters < VOTING_SET_CAP, "voting set below 2,000 cap (any stake admitted)",
          "%d vote accounts" % n_voters)

    id_bal = val(rpc("getBalance", [o.identity]))
    check(id_bal >= int(o.min_identity_sol * 1e9), "identity above floor",
          "%.6f SOL (floor %.4f)" % (id_bal / 1e9, o.min_identity_sol))
    acct = val(rpc("getAccountInfo", [o.vote, {"encoding": "jsonParsed"}]))
    if acct is None:
        check(False, "vote account exists", "NOT CREATED")
    else:
        info = acct["data"]["parsed"]["info"]
        check(acct["owner"].startswith("Vote111"), "vote account owned by vote program")
        check(info["nodePubkey"] == o.identity, "vote node == identity", info["nodePubkey"])
        w = info["authorizedWithdrawer"]
        check(w not in (o.identity, o.vote), "withdrawer is not the hot identity/vote key", w)
        if o.withdrawer:
            check(w == o.withdrawer, "withdrawer == expected cold key", w)
        check(bool(info.get("blsPubkeyCompressed")), "BLS pubkey registered (SIMD-0387)",
              info.get("blsPubkeyCompressed") or "missing: run vote-authorize-voter-checked")
        spare = acct["lamports"] - vote_rent
        check(spare >= VAT_LAMPORTS, "vote account covers next VAT (0.8 SOL above rent)",
              "%.6f SOL spare, epoch boundary in %.1f h" % (spare / 1e9, left_h))
        epochs_payable = max(0, spare // VAT_LAMPORTS)
        check(epochs_payable <= o.max_vat_epochs, "spend cap: VAT epochs payable <= cap",
              "%d payable, cap %d (excess = unbudgeted burn)" % (epochs_payable, o.max_vat_epochs))
        mine = [v for v in va["current"] + va["delinquent"] if v["votePubkey"] == o.vote]
        if mine:
            check(mine[0] in va["current"], "not delinquent", "stake %.4f SOL"
                  % (mine[0]["activatedStake"] / 1e9))

    # Budget for the dev's single funding transfer (all values live).
    fees = 8 * FEE
    info_rent = rpc("getMinimumBalanceForRentExemption", [650])  # validator-info, see publish script
    plan = {
        "vote_account_rent": vote_rent, "vat_one_epoch": VAT_LAMPORTS,
        "stake_min_delegation": min_del, "stake_account_rent": stake_rent,
        "identity_rent_floor": id_rent, "validator_info_rent_plus_2_sigs": info_rent + 2 * FEE,
        "tx_fees_8_sigs": fees,
    }
    total = sum(plan.values())
    budget = round(o.budget_sol * 1e9)
    # Next epoch boundary in America/New_York (EST/EDT).
    try:
        from zoneinfo import ZoneInfo
        tz = ZoneInfo("America/New_York")
    except Exception:
        tz = timezone(timedelta(hours=-5), name="EST")
    eta = datetime.now(tz) + timedelta(hours=left_h)
    eta_s = eta.strftime("%Y-%m-%d %I:%M %p %Z")
    report = {
        "validator_name": "SolanaOS",
        "agave_version_cluster": ver, "epoch": ep["epoch"],
        "next_epoch": ep["epoch"] + 1,
        "next_epoch_eta_america_new_york": eta_s,
        "slot_ms": round(slot_s * 1000, 1), "epoch_hours": round(epoch_h, 1),
        "hours_to_epoch_boundary": round(left_h, 1),
        "budget_lamports": budget, "one_epoch_plan_lamports": plan,
        "one_epoch_plan_total_sol": total / 1e9,
        "left_after_plan_sol": (budget - total) / 1e9,
        "vat_epochs_budget_covers": (budget - total + VAT_LAMPORTS) // VAT_LAMPORTS,
        "recoverable_after_exit_sol": (vote_rent + min_del + stake_rent + id_rent) / 1e9,
        "burned_sol": (VAT_LAMPORTS + fees) / 1e9,
        "checks": out, "fails": fails,
    }
    check(total <= budget, "one-epoch plan fits budget",
          "%.6f of %.2f SOL" % (total / 1e9, o.budget_sol))
    report["fails"] = fails
    if o.json:
        print(json.dumps(report, indent=1))
    else:
        print("validator: SolanaOS")
        for c in out:
            print("%s  %s%s" % ("PASS" if c["ok"] else "FAIL", c["check"],
                                ("  (" + c["detail"] + ")") if c["detail"] else ""))
        for k, v in report.items():
            if k not in ("checks",):
                print("%s: %s" % (k, v))
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
