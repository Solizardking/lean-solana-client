#!/usr/bin/env python3
"""Generate tests/shred/expected.lean: one signed Merkle FEC set for the Lean
shred parser / verifier (prog/shred/shred.lean).

Layout and hashing follow Agave v4.4.2's own source, read for this slice
(raw.githubusercontent.com/anza-xyz/agave/v4.4.2/ledger/src/...):

  shred.rs        ShredCommonHeader (83 B): signature[64], variant u8,
                  slot u64, index u32, version u16, fec_set_index u32 (LE)
                  DataShredHeader: parent_offset u16, flags u8, size u16 (88 B
                  with the common header); CodingShredHeader: num_data_shreds
                  u16, num_coding_shreds u16, position u16 (89 B)
                  ShredVariant::try_from: high nibble 0x6 MerkleCode, 0x7
                  MerkleCode resigned, 0x9 MerkleData, 0xB MerkleData
                  resigned; low nibble = proof_size; 0xA5 / 0x5A (legacy)
                  rejected
  shred/merkle.rs payload sizes: data 1203, code 1228 (PACKET_DATA_SIZE -
                  nonce); proof_offset = headers + capacity + 32 (chained
                  root) = payload - 20*proof_size - 64*resigned; merkle node
                  = sha256(LEAF_PREFIX || payload[64..proof_offset]);
                  signed data = the Merkle root (32 B)
  shred/merkle_tree.rs  join_nodes = sha256(NODE_PREFIX || a[..20] || b[..20]);
                  odd levels pair the last node with itself; proof entries are
                  the first 20 bytes of each sibling
  shred_data.rs / shred_code.rs  erasure shard index: data = index -
                  fec_set_index; code = num_data_shreds + position

The tree here is built bottom-up like MerkleTree::try_new_with_len, so the
Lean side (which walks the in-shred proof instead) is checked against a
different procedure. Fixed, valueless test inputs: leader seed 0x55*32,
slot 1000, fec_set_index 64, version 50093, chained root 0x77*32.
"""
import hashlib
import struct

# ---------------------------------------------------------------- ed25519 --
_q = 2**255 - 19
_L = 2**252 + 27742317777372353535851937790883648493
_d = (-121665 * pow(121666, _q - 2, _q)) % _q
_By = (4 * pow(5, _q - 2, _q)) % _q
_Bx = pow((_By * _By - 1) * pow(_d * _By * _By + 1, _q - 2, _q) % _q,
          (_q + 3) // 8, _q)
if (_Bx * _Bx - (_By * _By - 1) * pow(_d * _By * _By + 1, _q - 2, _q)) % _q:
    _Bx = _Bx * pow(2, (_q - 1) // 4, _q) % _q
if _Bx & 1:
    _Bx = _q - _Bx


def _add(P, Q):
    x1, y1 = P
    x2, y2 = Q
    t = _d * x1 * x2 * y1 * y2 % _q
    return ((x1 * y2 + x2 * y1) * pow(1 + t, _q - 2, _q) % _q,
            (y1 * y2 + x1 * x2) * pow(1 - t, _q - 2, _q) % _q)


def _mul(P, e):
    R = (0, 1)
    while e:
        if e & 1:
            R = _add(R, P)
        P = _add(P, P)
        e >>= 1
    return R


def _enc(P):
    x, y = P
    return (y | ((x & 1) << 255)).to_bytes(32, "little")


def _secret(seed):
    h = hashlib.sha512(seed).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= (1 << 254)
    return a, h[32:]


def pubkey(seed):
    a, _ = _secret(seed)
    return _enc(_mul((_Bx, _By), a))


def sign(seed, msg):
    a, prefix = _secret(seed)
    A = _enc(_mul((_Bx, _By), a))
    r = int.from_bytes(hashlib.sha512(prefix + msg).digest(), "little") % _L
    R = _enc(_mul((_Bx, _By), r))
    k = int.from_bytes(hashlib.sha512(R + A + msg).digest(), "little") % _L
    return R + ((r + k * a) % _L).to_bytes(32, "little")


# RFC 8032 section 7.1, TEST 1 (empty message): key and signature.
_T1 = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
assert pubkey(_T1).hex() == "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
assert sign(_T1, b"").hex() == (
    "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555"
    "fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")

# ------------------------------------------------------------ shred format --
LEAF_PREFIX = b"\x00SOLANA_MERKLE_SHREDS_LEAF"
NODE_PREFIX = b"\x01SOLANA_MERKLE_SHREDS_NODE"
assert len(LEAF_PREFIX) == len(NODE_PREFIX) == 26
DATA_PAYLOAD, CODE_PAYLOAD = 1203, 1228
DATA_HEADERS, CODE_HEADERS = 88, 89


def proof_size(n):
    bits = n.bit_length()
    return bits - 1 if n & (n - 1) == 0 else bits


def join(a, b):
    return hashlib.sha256(NODE_PREFIX + a[:20] + b[:20]).digest()


def tree(leaves):
    """All nodes, leaves first, root last (MerkleTree::try_new_with_len)."""
    nodes = list(leaves)
    size = len(leaves)
    while size > 1:
        off = len(nodes) - size
        for i in range(off, off + size, 2):
            nodes.append(join(nodes[i], nodes[min(i + 1, off + size - 1)]))
        size = (size + 1) >> 1
    return nodes


def proof(nodes, index, size):
    out, off = [], 0
    while size > 1:
        out.append(nodes[off + min(index ^ 1, size - 1)][:20])
        off += size
        size = (size + 1) >> 1
        index >>= 1
    return out


SEED = bytes([0x55] * 32)
LEADER = pubkey(SEED)
SLOT, FEC, VERSION = 1000, 64, 50093
CHAINED = bytes([0x77] * 32)
NUM_DATA, NUM_CODE = 3, 2
N = NUM_DATA + NUM_CODE
PS = proof_size(N)
assert PS == 3


def common(variant, index):
    return struct.pack("<BQIHI", variant, SLOT, index, VERSION, FEC)


shreds = []
for i in range(NUM_DATA):                        # data shreds, shard 0..2
    body = bytes((7 * i + j) & 0xFF for j in range(100 + 37 * i))
    flags = 0x40 if i == NUM_DATA - 1 else 0     # DATA_COMPLETE on the last
    size = DATA_HEADERS + len(body)
    hdr = common(0x90 | PS, FEC + i) + struct.pack("<HBH", 1, flags, size)
    p = bytearray(64) + hdr + body
    p += bytes(DATA_PAYLOAD - len(p))
    shreds.append(p)
for c in range(NUM_CODE):                        # coding shreds, shard 3..4
    hdr = common(0x60 | PS, FEC + c) + struct.pack("<HHH", NUM_DATA, NUM_CODE, c)
    p = bytearray(64) + hdr
    p += bytes((0xC0 + 3 * c + j) & 0xFF for j in range(CODE_PAYLOAD - len(p)))
    shreds.append(p)

for p in shreds:                                 # chained root before proof
    off = len(p) - 20 * PS
    p[off - 32:off] = CHAINED

leaves = []
for p in shreds:
    off = len(p) - 20 * PS
    leaves.append(hashlib.sha256(LEAF_PREFIX + bytes(p[64:off])).digest())
nodes = tree(leaves)
ROOT = nodes[-1]
SIG = sign(SEED, ROOT)
for k, p in enumerate(shreds):
    off = len(p) - 20 * PS
    p[off:] = b"".join(proof(nodes, k, N))
    p[:64] = SIG
assert [len(p) for p in shreds] == [1203] * 3 + [1228] * 2

ARRAYS = {f"shred{k}": bytes(p) for k, p in enumerate(shreds)}
ARRAYS["leaderPk"] = LEADER
ARRAYS["root"] = ROOT

out = ["-- GENERATED by scripts/gen_shred_expected.py -- do not edit by hand.",
       "namespace SX"]
for name, data in ARRAYS.items():
    out.append("")
    out.append(f"-- {name}: {len(data)} bytes")
    out.append(f"def put_{name} (dst w : UInt64) : UInt64 :=")
    stmts = []
    i = 0
    while i + 8 <= len(data):
        v = struct.unpack("<Q", data[i:i + 8])[0]
        stmts.append(f"store64 (dst + {i}) 0x{v:016x}")
        i += 8
    while i < len(data):
        stmts.append(f"store8 (dst + {i}) {data[i]}")
        i += 1
    body = " w\n  let w := ".join(stmts)
    out.append(f"  let w := {body} w")
    out.append("  w")
out.append("")
out.append("end SX")
print("\n".join(out))
