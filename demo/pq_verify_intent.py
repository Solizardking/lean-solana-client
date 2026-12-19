#!/usr/bin/env python3
"""Check an ML-DSA-44 intent against finalized registry data (read-only)."""

import argparse
import base64
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import urllib.request

from pq_registry import b58decode, decode_record, derive_record_pda, RegistryError

GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
PROGRAM = "4Qsunqiug2kSojoMWPPtnfShe7U3M3KiWmnBWPBrDkig"
RPC = "https://api.mainnet-beta.solana.com"
DEFAULT_HOST = Path(__file__).resolve().parent / "pq-intent-host/target/release/lean-client-pq-intent-host"


def address(value):
    if not re.fullmatch(r"[1-9A-HJ-NP-Za-km-z]{32,44}", value):
        raise ValueError("expected a base58 address")
    decoded = b58decode(value)
    if len(decoded) != 32:
        raise ValueError("address must decode to 32 bytes")
    return decoded


def u64(value):
    if type(value) is not int or not 0 <= value < 1 << 64:
        raise ValueError("expected an unsigned 64-bit integer")
    return value


def unhex(value, limit, exact=True):
    if not isinstance(value, str) or len(value) > 2 * limit or (
        exact and len(value) != 2 * limit
    ) or len(value) % 2 or not re.fullmatch(r"[0-9a-fA-F]+", value):
        raise ValueError("invalid hex field")
    return bytes.fromhex(value)


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON field")
        result[key] = value
    return result


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None


def rpc(method, params):
    if method not in {"getGenesisHash", "getAccountInfo"}:
        raise ValueError("read-only RPC method required")
    request = urllib.request.Request(
        os.environ.get("PQ_RPC_MAINNET") or RPC,
        data=json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params)).encode(),
        headers={"Content-Type": "application/json"},
    )
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=15) as response:
            raw = response.read(32769)
        if len(raw) > 32768:
            raise ValueError("RPC response too large")
        result = json.loads(raw, object_pairs_hook=unique)
        if result["jsonrpc"] != "2.0" or result["id"] != 1 or "error" in result:
            raise ValueError("invalid RPC response")
        return result["result"]
    except Exception as exc:
        # Do not leak a private endpoint or data returned by it.
        raise ValueError(f"{method} failed ({type(exc).__name__})") from None


def lookup_record(authority, query=rpc):
    """Validate a finalized account returned by the configured RPC."""
    address(authority)
    if query("getGenesisHash", []) != GENESIS:
        raise ValueError("RPC genesis does not match the pinned Solana mainnet genesis")
    pda, _ = derive_record_pda(authority, PROGRAM)
    result = query("getAccountInfo", [pda, {"encoding": "base64", "commitment": "finalized"}])
    slot, account = u64(result["context"]["slot"]), result["value"]
    if account is None:
        raise ValueError("no finalized registry record at the derived PDA")
    if account["owner"] != PROGRAM or account["executable"] is not False:
        raise ValueError("wrong owner or executable registry record")
    data = account["data"]
    if not isinstance(data, list) or len(data) != 2 or data[1] != "base64":
        raise ValueError("unexpected account encoding")
    record = decode_record(base64.b64decode(data[0], validate=True))
    if record["authority"] != authority or not (
        record["registered_slot"] <= record["updated_slot"] <= slot
    ):
        raise ValueError("wrong authority or invalid record slots")
    return pda, slot, record


def inspect_record(authority, query=rpc):
    pda, slot, record = lookup_record(authority, query)
    return dict(registry_record_checked=True, signature_valid=None, cluster="mainnet",
                registry=PROGRAM, record_pda=pda, finalized_context_slot=slot,
                record=record, nonce_consumed=False, action_executed=False)


def verify(args, query=rpc):
    authority = address(args.authority)
    verifier = address(args.verifier)
    action = unhex(args.action_digest, 32)
    next_nonce = u64(args.expected_nonce)
    with args.envelope.open("rb") as f:
        raw = f.read(16385)
    if len(raw) > 16384:
        raise ValueError("envelope too large")
    envelope = json.loads(raw, object_pairs_hook=unique)
    if not isinstance(envelope, dict) or set(envelope) != {
        "nonce", "expires_slot", "key_hex", "signature_hex", "proof_hex",
    }:
        raise ValueError("unexpected envelope fields")
    nonce, expiry = u64(envelope["nonce"]), u64(envelope["expires_slot"])
    key = unhex(envelope["key_hex"], 1312)
    signature = unhex(envelope["signature_hex"], 2420)
    proof = unhex(envelope["proof_hex"], 102, exact=False)

    pda, slot, record = lookup_record(args.authority, query)
    schemes = [s["id"] for s in record["schemes"]]
    frame = (
        address(GENESIS) + address(PROGRAM) + verifier + authority + action
        + bytes.fromhex(record["commitment"]) + struct.pack("<QQQQ", nonce, expiry, slot, next_nonce)
        + bytes([len(schemes)]) + struct.pack("<" + "H" * len(schemes), *schemes)
        + key + signature + proof
    )
    run = subprocess.run([str(args.host.resolve())], input=frame, capture_output=True, timeout=10)
    if run.returncode != 0:
        raise ValueError("verifier rejected the intent: " + run.stderr.decode(errors="replace").strip())
    return dict(registry_record_checked=True, signature_valid=True, cluster="mainnet", registry=PROGRAM,
                record_pda=pda, finalized_context_slot=slot,
                nonce=nonce, nonce_consumed=False, action_executed=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--authority", required=True, help="expected registry authority address")
    parser.add_argument("--lookup-only", action="store_true", help="print the finalized record without checking a signature")
    parser.add_argument("--verifier", help="expected verifier domain address")
    parser.add_argument("--action-digest", help="trusted action digest, 32-byte hex")
    parser.add_argument("--expected-nonce", type=int, help="expected nonce from trusted state")
    parser.add_argument("--envelope", type=Path)
    parser.add_argument("--host", default=DEFAULT_HOST, type=Path, help="local built Rust adapter")
    args = parser.parse_args()
    verify_only = ("verifier", "action_digest", "expected_nonce", "envelope")
    if args.lookup_only and any(getattr(args, name) is not None for name in verify_only):
        parser.error("--lookup-only cannot be combined with intent arguments")
    if not args.lookup_only and any(getattr(args, name) is None for name in verify_only):
        parser.error("provide --lookup-only or all four intent arguments")
    try:
        result = inspect_record(args.authority) if args.lookup_only else verify(args)
        print(json.dumps(result, indent=2))
    except (ValueError, KeyError, TypeError, OSError, RegistryError, subprocess.TimeoutExpired) as error:
        print(f"Not verified: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
