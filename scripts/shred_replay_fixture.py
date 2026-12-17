#!/usr/bin/env python3
"""Offline Agave 4.4.2 32:32 FEC fixture parity. Not a live slot decoder."""

import hashlib
import hmac
import struct

from shred_receipt import receipt_for

N = 32
M = 64
# GF(256), polynomial x^8 + x^4 + x^3 + x^2 + 1.
EXP = [1]
for _ in range(254):
    x = EXP[-1] << 1
    EXP.append(x ^ 0x11D if x & 0x100 else x)
LOG = {v: k for k, v in enumerate(EXP)}
MUL = tuple(bytes(EXP[(LOG[a] + LOG[b]) % 255] if a and b else 0
                  for b in range(256)) for a in range(256))


def invert(matrix):
    size = len(matrix)
    aug = [list(row) + [int(i == j) for j in range(size)]
           for i, row in enumerate(matrix)]
    for i in range(size):
        pivot = next((j for j in range(i, size) if aug[j][i]), None)
        if pivot is None:
            raise ValueError("singular FEC matrix")
        aug[i], aug[pivot] = aug[pivot], aug[i]
        aug[i] = list(bytes(aug[i]).translate(MUL[EXP[-LOG[aug[i][i]] % 255]]))
        for j, row in enumerate(aug):
            if j != i and row[i]:
                aug[j] = [a ^ b for a, b in zip(row, bytes(aug[i]).translate(MUL[row[i]]))]
    return [row[size:] for row in aug]


def combine(coeffs, shards):
    width = len(shards[0])
    value = 0
    for coefficient, shard in zip(coeffs, shards):
        if coefficient:
            value ^= int.from_bytes(shard.translate(MUL[coefficient]), "little")
    return value.to_bytes(width, "little")


def generator():
    # Systematic Vandermonde: V times the inverse of its first 32 rows.
    v = [bytes([1] + [EXP[(LOG[i] * j) % 255] if i else 0
                       for j in range(1, N)]) for i in range(M)]
    inv = [bytes(row) for row in invert(v[:N])]
    return [combine(row, inv) for row in v]


ROWS = generator()


def reassemble(payloads, *, slot, leader, expected_root, expected_digest):
    """Return source bytes only after verified input and exact fixture digest match.

    Supports a single resigned last-in-slot batch at index zero. Both the signed
    batch root and the expected digest are trusted fixture pins supplied by the caller.
    Does not decode entries or infer fork, finality, or execution.
    """
    if len(leader) != 32 or len(expected_root) != 32 or len(expected_digest) != 32:
        raise ValueError("invalid fixture pins")
    shards = {}
    version = None
    for count, payload in enumerate(payloads, 1):
        if count > M:
            raise ValueError("too many fixture shreds")
        if not payload or payload[64:65] not in (b"\xb6", b"\x76"):
            raise ValueError("not a resigned 32:32 fixture variant")
        receipt = receipt_for(payload, slot, leader)
        if receipt["status"] != "verified" or receipt["merkle_root"] != expected_root.hex():
            raise ValueError("fixture shred failed leader or root verification")
        shred = receipt["shred"]
        if shred["fec_set_index"] != 0 or version not in (None, shred["version"]):
            raise ValueError("mixed FEC sets or versions")
        version = shred["version"]
        index = shred["erasure_shard_index"]
        if shred["kind"] == "data":
            if not 0 <= index < N:
                raise ValueError("data index outside fixture")
            shard = payload[64:987]
        else:
            data, coding, position = struct.unpack_from("<HHH", payload, 83)
            if (data, coding) != (N, N) or not 0 <= position < N or shred["index"] != position:
                raise ValueError("unexpected coding layout")
            if index != N + position:
                raise ValueError("inconsistent coding index")
            shard = payload[89:1012]
        if index in shards or len(shard) != 923:
            raise ValueError("duplicate or truncated fixture shard")
        shards[index] = shard
    if len(shards) < N:
        raise ValueError("not enough unique shards")
    selected = sorted(shards)[:N]
    available = [shards[i] for i in selected]
    data = [combine(row, available) for row in invert([ROWS[i] for i in selected])]
    if any(combine(ROWS[i], data) != shard for i, shard in shards.items()):
        raise ValueError("inconsistent Reed–Solomon parity")
    bodies = []
    parent = None
    for i, shard in enumerate(data):
        variant, got_slot, index, got_version, fec, offset, flags, size = struct.unpack_from(
            "<BQ I H I H B H", shard)
        if ((variant, got_slot, index, got_version, fec) != (0xB6, slot, i, version, 0)
                or parent not in (None, offset) or not 0 < offset <= slot
                or flags & 0xC0 != (0xC0 if i == N - 1 else 0)
                or not 88 <= size <= 987):
            raise ValueError("invalid recovered fixture header")
        parent = offset
        bodies.append(shard[24:size - 64])
    output = b"".join(bodies)
    if not hmac.compare_digest(hashlib.sha256(output).digest(), expected_digest):
        raise ValueError("recovered bytes do not match fixture digest")
    return output
