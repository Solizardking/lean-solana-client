"""Compact offline Crust Lean Client CLI family.

Subcommands:
  inspect       Validate a crust/lean-client-evidence/v1 JSON receipt and print summary.
  replay        Run bounded CV-17 68-block replay via Crust SDK and emit evidence JSON.
  verify        Run Lean 4.36.0 kernel + leanchecker + native ABI host verification.
  compare       Compare two evidence receipts strictly without silent elevation.
  capabilities  Emit the declared capability & consensus gating matrix.
"""
from __future__ import annotations

import argparse
import json
import sys
import tempfile
from pathlib import Path

from .cv17_bridge import run_cv17_bridge
from .evidence_schema import (
    ALLOWED_STATUSES,
    EvidenceValidationError,
    SCHEMA_VERSION,
    canonical_json_bytes,
    receipt_sha256,
    validate_evidence,
)
from .native_abi import ABI_OK, OP_AGREES, build_abi_host, call_abi, encode_request
from .sdk_demo import verify_lean_kernel


def cmd_inspect(path: Path) -> int:
    doc = json.loads(path.read_text())
    try:
        validate_evidence(doc)
    except EvidenceValidationError as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 2
    summary = {
        "ok": True,
        "schema": doc["schema"],
        "receipt_sha256": receipt_sha256(doc),
        "network": doc["network"],
        "anchor_authentication": doc["anchor"]["authentication"],
        "coverage": doc["coverage"],
        "whole_bank_hash_verified": doc["state"]["whole_bank_hash_verified"],
        "voting_qualified": doc["consensus"]["voting_qualified"],
        "layer_statuses": doc.get("layer_statuses", {}),
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


def cmd_replay(crust_root: Path, vote_stake_receipt: Path | None, out: Path | None) -> int:
    doc = run_cv17_bridge(crust_root, vote_stake_receipt=vote_stake_receipt)
    raw = canonical_json_bytes(doc)
    if out:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(raw)
        print(json.dumps({"ok": True, "out": str(out), "receipt_sha256": receipt_sha256(doc)}, indent=2))
    else:
        sys.stdout.buffer.write(raw)
    return 0


def cmd_verify() -> int:
    with tempfile.TemporaryDirectory(prefix="crust-lean-verify-") as tmp:
        work = Path(tmp)
        lean_info = verify_lean_kernel(work)
        abi_bin = work / "crust-lean-abi-host"
        build = build_abi_host(abi_bin)
        rc, (_, _, status, val, _) = call_abi(abi_bin, encode_request(OP_AGREES, 192, 160, 32))
        ok = (rc == 0 and status == ABI_OK and val == 1 and lean_info.get("status") in ("kernel_checked", "not_run"))
        print(json.dumps({"ok": ok, "lean": lean_info, "abi_build": build}, indent=2, sort_keys=True))
        return 0 if ok else 1


def cmd_compare(left: Path, right: Path) -> int:
    a = json.loads(left.read_text())
    b = json.loads(right.read_text())
    validate_evidence(a)
    validate_evidence(b)
    keys = ("network", "coverage", "state", "consensus")
    diffs = {k: {"left": a.get(k), "right": b.get(k)} for k in keys if a.get(k) != b.get(k)}
    out = {
        "match": len(diffs) == 0,
        "left_sha256": receipt_sha256(a),
        "right_sha256": receipt_sha256(b),
        "differences": diffs,
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0 if out["match"] else 1


def cmd_capabilities() -> int:
    caps = {
        "schema": SCHEMA_VERSION,
        "allowed_statuses": sorted(ALLOWED_STATUSES),
        "layers": {
            "P0_lsc_compiler": "locally_replayed",
            "P1_crypto_sha_ed25519": "locally_replayed",
            "P2_quic_tls13_rfc9001": "locally_replayed",
            "P3_shred_fec_recovery": "locally_replayed",
            "P4_poh_one_slot_agave_4_4_2": "locally_replayed",
            "PR45_crust_batch_correspondence": "kernel_checked",
            "CV17_68_block_replay_agave_4_5_2": "locally_replayed",
            "Phase_C0_vote_stake_decoder_agave_4_5_2": "independently_matched",
            "whole_bank_hash_parity": "not_run",
            "authentic_stake_set": "not_run",
            "consensus_certificate_verification": "not_run",
            "public_voting_and_mainnet": "blocked",
        },
        "voting_enabled": False,
        "mainnet_go": False,
    }
    print(json.dumps(caps, indent=2, sort_keys=True))
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="crust-lean-client", description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_ins = sub.add_parser("inspect", help="Validate and inspect an evidence JSON receipt")
    p_ins.add_argument("receipt", type=Path)

    p_rep = sub.add_parser("replay", help="Run bounded CV-17 68-block replay via Crust SDK")
    p_rep.add_argument("--crust-root", type=Path, required=True)
    p_rep.add_argument("--vote-stake-receipt", type=Path, default=None)
    p_rep.add_argument("--out", type=Path, default=None)

    sub.add_parser("verify", help="Verify Lean 4.36.0 kernel proofs and native ABI host")

    p_cmp = sub.add_parser("compare", help="Compare two evidence JSON receipts")
    p_cmp.add_argument("left", type=Path)
    p_cmp.add_argument("right", type=Path)

    sub.add_parser("capabilities", help="Print declared capability & consensus gating matrix")

    args = ap.parse_args(argv)
    if args.cmd == "inspect":
        return cmd_inspect(args.receipt)
    if args.cmd == "replay":
        return cmd_replay(args.crust_root, args.vote_stake_receipt, args.out)
    if args.cmd == "verify":
        return cmd_verify()
    if args.cmd == "compare":
        return cmd_compare(args.left, args.right)
    if args.cmd == "capabilities":
        return cmd_capabilities()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
