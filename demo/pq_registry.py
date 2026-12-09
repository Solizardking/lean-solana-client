#!/usr/bin/env python3
"""PQ key registry read path (clawd-pq-key-registry).

Read-only client for the Clawd PQ key registry program: given a wallet
(Ed25519 authority) address, derive its registry record PDA
(["pq-key-registry", authority]), fetch the account, and decode the
120-byte record exactly as the program's interface crate defines it
(clawd-pq-key-registry-interface/src/state.rs):

    off len field
      0   8 discriminator  b"CLWDPQKR"
      8   1 version        1
      9   1 key_count      1..=8
     10   6 reserved       zero
     16  32 authority      Ed25519 pubkey
     48  32 commitment     Merkle commitment over the authority's PQ
                           public keys (commitment.rs: SHA-256 tree over
                           domain-tagged leaves, root bound to the
                           authority and key count). The raw public keys
                           are NOT stored on chain by design; verifiers
                           check them off chain against this commitment
                           with inclusion proofs.
     80  16 schemes        8 x u16 LE, ascending, zero padded
     96   8 deposit        lamports held as the refundable deposit
    104   8 registered_slot
    112   8 updated_slot

Clusters: mainnet program E47J9WGgbnTUE4fi5s9kfeq3cpgCGXV273itGNEA6weW,
devnet program 42u3sULmoTU9FTL26CXeXnDGEHevNy6sqmVQCE4VDDFj. RPC
endpoints are env-configurable (PQ_RPC_MAINNET / PQ_RPC_DEVNET) and
default to the public cluster endpoints. Stdlib only.
"""
import base64, hashlib, json, os, struct, urllib.error, urllib.request

PROGRAMS = {
    "mainnet": "E47J9WGgbnTUE4fi5s9kfeq3cpgCGXV273itGNEA6weW",
    "devnet": "42u3sULmoTU9FTL26CXeXnDGEHevNy6sqmVQCE4VDDFj",
}
_RPC_DEFAULTS = {
    "mainnet": "https://api.mainnet-beta.solana.com",
    "devnet": "https://api.devnet.solana.com",
}
SEED_PREFIX = b"pq-key-registry"
DISCRIMINATOR = b"CLWDPQKR"
VERSION = 1
RECORD_LEN = 120
MAX_KEYS = 8

# scheme id -> (name, family, public_key_len, signature_len); mirrors
# clawd-pq-key-registry-interface/src/scheme.rs. None = reserved/unknown
# length. Ids not in this table decode as "unknown".
SCHEMES = {
    0x0001: ("fn-dsa-512", "lattice-ntru", 897, 666),
    0x0002: ("fn-dsa-1024", "lattice-ntru", None, None),
    0x0010: ("slh-dsa-sha2-128s", "hash-stateless", 32, 7856),
    0x0011: ("slh-dsa-shake-128s", "hash-stateless", 32, 7856),
    0x0020: ("ml-dsa-44", "lattice-module", 1312, 2420),
    0x0030: ("xmss-reserved", "hash-stateful", None, None),
    0x0031: ("lms-reserved", "hash-stateful", None, None),
    0x0040: ("ax-reserved", "consensus-reserved", None, None),
}

_B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
_B58_IDX = {c: i for i, c in enumerate(_B58)}


class RegistryError(Exception):
    """Lookup failed (bad input, RPC failure, malformed record)."""


def b58decode(s):
    if not isinstance(s, str) or not s:
        raise RegistryError("address must be a non-empty base58 string")
    n = 0
    for ch in s:
        if ch not in _B58_IDX:
            raise RegistryError(f"invalid base58 character: {ch!r}")
        n = n * 58 + _B58_IDX[ch]
    pad = len(s) - len(s.lstrip("1"))
    body = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return b"\x00" * pad + body


def b58encode(b):
    n = int.from_bytes(b, "big")
    pad = len(b) - len(b.lstrip(b"\x00"))
    out = ""
    while n:
        n, r = divmod(n, 58)
        out = _B58[r] + out
    return "1" * pad + out


# ── PDA derivation ─────────────────────────────────────────────────────────
_P = 2 ** 255 - 19
_D = (-121665 * pow(121666, _P - 2, _P)) % _P


def _is_on_curve(h):
    """True if the 32 bytes are a valid compressed Ed25519 point."""
    y = int.from_bytes(h, "little") & ((1 << 255) - 1)
    if y >= _P:
        return False
    y2 = y * y % _P
    x2 = (y2 - 1) * pow((_D * y2 + 1) % _P, _P - 2, _P) % _P
    return x2 == 0 or pow(x2, (_P - 1) // 2, _P) == 1


def derive_record_pda(authority_b58, program_b58):
    authority = b58decode(authority_b58)
    if len(authority) != 32:
        raise RegistryError("wallet address must decode to 32 bytes")
    program = b58decode(program_b58)
    for bump in range(255, -1, -1):
        h = hashlib.sha256(
            SEED_PREFIX + authority + bytes([bump]) + program
            + b"ProgramDerivedAddress").digest()
        if not _is_on_curve(h):
            return b58encode(h), bump
    raise RegistryError("no viable PDA bump found")


# ── record decode (mirrors RegistryRecord::unpack strictness) ─────────────
def decode_record(data):
    bad = "malformed registry record"
    if len(data) != RECORD_LEN or data[0:8] != DISCRIMINATOR or data[8] != VERSION:
        raise RegistryError(bad)
    n = data[9]
    if n == 0 or n > MAX_KEYS or any(data[10:16]):
        raise RegistryError(bad)
    if any(data[80 + 2 * n:96]):
        raise RegistryError(bad)
    schemes = []
    for i in range(n):
        sid = struct.unpack_from("<H", data, 80 + 2 * i)[0]
        name, family, pk_len, sig_len = SCHEMES.get(
            sid, ("unknown", "unknown", None, None))
        schemes.append({
            "id": sid,
            "name": name,
            "family": family,
            "public_key_len": pk_len,
            "signature_len": sig_len,
        })
    return {
        "authority": b58encode(data[16:48]),
        "commitment": data[48:80].hex(),
        "key_count": n,
        "schemes": schemes,
        "deposit_lamports": struct.unpack_from("<Q", data, 96)[0],
        "registered_slot": struct.unpack_from("<Q", data, 104)[0],
        "updated_slot": struct.unpack_from("<Q", data, 112)[0],
    }


# ── RPC ────────────────────────────────────────────────────────────────────
def _rpc_url(cluster):
    env = {"mainnet": "PQ_RPC_MAINNET", "devnet": "PQ_RPC_DEVNET"}[cluster]
    return os.environ.get(env) or _RPC_DEFAULTS[cluster]


def _get_account(address, cluster):
    payload = {"jsonrpc": "2.0", "id": 1, "method": "getAccountInfo",
               "params": [address, {"encoding": "base64"}]}
    req = urllib.request.Request(
        _rpc_url(cluster), data=json.dumps(payload).encode(),
        headers={"Content-Type": "application/json",
                 "User-Agent": "Mozilla/5.0 (compatible; lean-solana-client-demo)"})
    last = None
    for _attempt in range(2):
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                body = json.loads(resp.read().decode("utf-8", "replace"))
            if body.get("error"):
                raise RegistryError(f"RPC error: {body['error'].get('message')}")
            return body.get("result", {}).get("value")
        except RegistryError:
            raise
        except Exception as e:  # DNS / connect / timeout / TLS
            last = e
    raise RegistryError(f"RPC getAccountInfo failed: {type(last).__name__}: {last}")


def lookup(wallet, cluster="mainnet"):
    """Look up a wallet's PQ registry record.

    Returns {"registered": False, ...} (with the derived record PDA) when
    the wallet has no record — a clean negative, not an error. Raises
    RegistryError for bad input, RPC failure, or a malformed record.
    """
    if cluster not in PROGRAMS:
        raise RegistryError(f"unknown cluster: {cluster!r} (mainnet|devnet)")
    program = PROGRAMS[cluster]
    pda, bump = derive_record_pda(wallet, program)
    out = {
        "wallet": wallet,
        "cluster": cluster,
        "program": program,
        "record_pda": pda,
        "pda_bump": bump,
        "registered": False,
    }
    value = _get_account(pda, cluster)
    if value is None:
        return out
    raw = base64.b64decode(value["data"][0])
    rec = decode_record(raw)
    out.update(rec)
    out["registered"] = True
    out["record_lamports"] = value.get("lamports")
    return out
