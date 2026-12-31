"""Versioned evidence schema (crust/lean-client-evidence/v1) and fail-closed validator.

Enforces explicit status vocabulary and prevents silent elevation of unauthenticated,
partial, or unproved results into finality, whole-bank parity, or voting readiness.
"""
from __future__ import annotations

import hashlib
import json
from typing import Any

SCHEMA_VERSION = "crust/lean-client-evidence/v1"

ALLOWED_STATUSES = frozenset({
    "observed",
    "trusted_rpc",
    "locally_replayed",
    "independently_matched",
    "kernel_checked",
    "authenticated",
    "unsupported",
    "blocked",
    "not_run",
})

REQUIRED_TOP_KEYS = (
    "schema",
    "network",
    "genesis",
    "anchor",
    "inputs",
    "producer",
    "reference",
    "coverage",
    "state",
    "proof",
    "consensus",
    "runtime",
    "limits",
    "independent_replay",
    "replay_commands",
)


class EvidenceValidationError(ValueError):
    """Raised when an evidence document violates schema rules or attempts silent status elevation."""


def canonical_json_bytes(doc: dict[str, Any]) -> bytes:
    return (json.dumps(doc, indent=2, sort_keys=True) + "\n").encode("utf-8")


def receipt_sha256(doc: dict[str, Any]) -> str:
    return hashlib.sha256(canonical_json_bytes(doc)).hexdigest()


def validate_evidence(doc: dict[str, Any]) -> list[str]:
    """Validate a crust/lean-client-evidence/v1 document. Raises EvidenceValidationError on any violation."""
    if not isinstance(doc, dict):
        raise EvidenceValidationError("evidence document must be a JSON object")
    missing = [k for k in REQUIRED_TOP_KEYS if k not in doc]
    if missing:
        raise EvidenceValidationError(f"missing required top-level keys: {missing}")
    if doc["schema"] != SCHEMA_VERSION:
        raise EvidenceValidationError(f"unexpected schema {doc['schema']!r}; expected {SCHEMA_VERSION!r}")

    anchor = doc["anchor"]
    if not isinstance(anchor, dict) or anchor.get("authentication") not in ALLOWED_STATUSES:
        raise EvidenceValidationError(f"invalid anchor.authentication: {anchor!r}")

    state = doc["state"]
    if not isinstance(state, dict) or not isinstance(state.get("whole_bank_hash_verified"), bool):
        raise EvidenceValidationError("state.whole_bank_hash_verified must be a bool")

    consensus = doc["consensus"]
    if not isinstance(consensus, dict):
        raise EvidenceValidationError("consensus must be an object")
    for flag in ("authentic_stake_set", "certificate_verified", "voting_qualified"):
        if not isinstance(consensus.get(flag), bool):
            raise EvidenceValidationError(f"consensus.{flag} must be a bool")

    # Anti-elevation invariants (fail closed)
    if state["whole_bank_hash_verified"] and anchor["authentication"] not in ("authenticated", "independently_matched"):
        raise EvidenceValidationError(
            "silent elevation rejected: state.whole_bank_hash_verified=true requires authenticated or independently_matched anchor"
        )
    if consensus["voting_qualified"]:
        if not (
            consensus["authentic_stake_set"]
            and consensus["certificate_verified"]
            and state["whole_bank_hash_verified"]
            and doc.get("independent_replay") is True
        ):
            raise EvidenceValidationError(
                "silent elevation rejected: consensus.voting_qualified=true requires authentic_stake_set, "
                "certificate_verified, whole_bank_hash_verified, and independent_replay=true"
            )

    layer_statuses = doc.get("layer_statuses", {})
    if layer_statuses:
        if not isinstance(layer_statuses, dict):
            raise EvidenceValidationError("layer_statuses must be an object if present")
        for layer, st in layer_statuses.items():
            if st not in ALLOWED_STATUSES:
                raise EvidenceValidationError(f"invalid status {st!r} for layer {layer!r}")

    if not isinstance(doc["limits"], list) or not all(isinstance(x, str) for x in doc["limits"]):
        raise EvidenceValidationError("limits must be a list of strings")
    if not isinstance(doc["replay_commands"], list) or not all(isinstance(x, str) for x in doc["replay_commands"]):
        raise EvidenceValidationError("replay_commands must be a list of strings")

    return list(REQUIRED_TOP_KEYS)
