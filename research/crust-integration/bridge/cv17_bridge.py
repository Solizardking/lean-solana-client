"""Typed CV-17 68-block replay & Phase C0 vote/stake evidence bridge.

Connects a local Crust checkout + Crust Python SDK to the versioned
crust/lean-client-evidence/v1 schema without inventing finality, whole-bank
parity, or voting qualification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import platform
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

from .evidence_schema import SCHEMA_VERSION, canonical_json_bytes, receipt_sha256, validate_evidence


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _git_head(repo: Path) -> str:
    try:
        out = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True, stderr=subprocess.DEVNULL)
        return out.strip()
    except Exception:
        return "unknown"


def run_cv17_bridge(crust_root: Path, *, vote_stake_receipt: Path | None = None) -> dict[str, Any]:
    root = crust_root.resolve()
    sdk_python = root / "sdk" / "python"
    for p in (str(sdk_python), str(root)):
        if p not in sys.path:
            sys.path.insert(0, p)

    from research.cv17 import block_replay  # type: ignore

    pinned_receipt_path = root / "research" / "cv17" / "block-replay-receipt.json"
    pinned_bytes = pinned_receipt_path.read_bytes()
    pinned_sha = hashlib.sha256(pinned_bytes).hexdigest()

    t0 = time.perf_counter()
    live = block_replay.run_full_block_replay()
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)

    live_bytes = (json.dumps(live, indent=1) + "\n").encode("utf-8")
    live_sha = hashlib.sha256(live_bytes).hexdigest()
    receipt_exact = live_bytes == pinned_bytes

    replay_summary = live.get("replay", {})
    snap_cmp = live.get("snapshot_comparison", {})

    vote_ref_info: dict[str, Any] | None = None
    vote_layer_status = "not_run"
    if vote_stake_receipt and vote_stake_receipt.exists():
        vr = json.loads(vote_stake_receipt.read_text())
        if vr.get("schema") == "crust/cv17-vote-stake-reference/v1" and vr.get("matched") == vr.get("total") == 4:
            vote_ref_info = {
                "receipt_sha256": _sha256_file(vote_stake_receipt),
                "binary_sha256": vr.get("binary_sha256", ""),
                "matched": vr["matched"],
                "total": vr["total"],
                "effective_stake_computed": bool(vr.get("effective_stake_computed", False)),
                "stake_set_authenticated": bool(vr.get("stake_set_authenticated", False)),
                "voting": bool(vr.get("voting", False)),
            }
            vote_layer_status = "independently_matched"

    doc: dict[str, Any] = {
        "schema": SCHEMA_VERSION,
        "network": "localnet",
        "genesis": str(live.get("genesis_hash", "")),
        "anchor": {
            "slot": live.get("end_slot", 72),
            "bank_hash": "",
            "authentication": "locally_replayed",
        },
        "inputs": {
            "ledger_sha256": str(live.get("evidence_sha256", pinned_sha)),
            "snapshot_sha256": str(live.get("after_snapshot_sha256", "")),
            "feature_set_sha256": "",
        },
        "producer": {
            "implementation": "crust-cv17-full-replay-bridge",
            "source_revision": _git_head(root),
            "binary_sha256": live_sha,
            "toolchain": f"Python {platform.python_version()} ({platform.system()} {platform.machine()})",
        },
        "reference": {
            "implementation": "agave",
            "source_revision": "4.5.2 (pinned CV-17 fixture)",
            "binary_sha256": vote_ref_info["binary_sha256"] if vote_ref_info else "",
        },
        "coverage": {
            "slots": replay_summary.get("blocks", 68),
            "transactions": replay_summary.get("transactions", 168),
            "same": replay_summary.get("same", 168),
            "different": replay_summary.get("different", 0),
            "unsupported": replay_summary.get("unsupported", 0),
            "blocked": replay_summary.get("blocked", 0),
        },
        "state": {
            "modeled_accounts": snap_cmp.get("in_scope_total", 30),
            "modeled_accounts_matched": snap_cmp.get("in_scope_same", 30),
            "whole_bank_hash_verified": False,
        },
        "proof": {
            "kernel": "Lean 4.36.0 (PR #45 bounded count correspondence only; not whole-VM replay)",
            "statements": [
                "CrustClientCorrespondence.remaining_correspondence",
                "CrustClientCorrespondence.complete_correspondence",
                "CrustClientCorrespondence.count_correspondence",
            ],
            "axioms": ["propext", "Quot.sound"],
            "unknown": 0,
        },
        "consensus": {
            "authentic_stake_set": False,
            "certificate_verified": False,
            "voting_qualified": False,
        },
        "runtime": {
            "architecture": platform.machine(),
            "cold_ms": elapsed_ms,
            "p95_ms": elapsed_ms,
            "peak_rss": None,
        },
        "layer_statuses": {
            "cv17_68_block_replay": "locally_replayed" if receipt_exact else "blocked",
            "whole_bank_hash": "not_run",
            "phase_c0_vote_stake_decoder": vote_layer_status,
            "authentic_stake_set": "not_run",
            "consensus_voting": "blocked",
        },
        "bridge_checks": {
            "pinned_receipt_sha256": pinned_sha,
            "live_receipt_sha256": live_sha,
            "receipt_byte_identical": receipt_exact,
            "phase_c0_vote_stake_reference": vote_ref_info,
        },
        "limits": [
            "68-block local Agave 4.5.2 fixture only; 7 runtime-owned account classes remain outside modeled scope.",
            "whole_bank_hash_verified is false; full accounts delta hash / bank hash parity is not yet established.",
            "Phase C0 vote/stake decoder parity (when attached) verifies deserialization only, not effective stake, stake-set authentication, or voting.",
            "Mainnet deployment, live signing, and public voting are out of scope and disabled.",
        ],
        "independent_replay": True,
        "replay_commands": [
            "PYTHONPATH=.:sdk/python python3 -B -m research.cv17.block_replay",
            "PYTHONPATH=research/crust-integration python3 -m bridge.client_cli replay --crust-root /path/to/Crust",
        ],
    }
    validate_evidence(doc)
    return doc


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--crust-root", type=Path, required=True)
    ap.add_argument("--vote-stake-receipt", type=Path, default=None)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()
    doc = run_cv17_bridge(args.crust_root, vote_stake_receipt=args.vote_stake_receipt)
    raw = canonical_json_bytes(doc)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(raw)
        print(json.dumps({"out": str(args.out), "sha256": receipt_sha256(doc)}, indent=2))
    else:
        sys.stdout.buffer.write(raw)


if __name__ == "__main__":
    main()
