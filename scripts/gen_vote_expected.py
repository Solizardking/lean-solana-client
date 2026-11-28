#!/usr/bin/env python3
"""Generate tests/solana/expected.lean: hand-computed vote-program vectors
for the Lean vote encoder tests.

Every byte below is constructed here, field by field, from the Agave vote
program's bincode layouts (independent of the Lean encoder), so the test
compares two independent implementations of the same spec:

  VoteInstruction::UpdateVoteState (bincode, via Instruction::new_with_bincode
  in solana-program src/vote/instruction.rs):
    u32 LE discriminant 8
    VoteStateUpdate (solana-program src/vote/state/mod.rs):
      lockouts:  VecDeque<Lockout> = u64 LE count, then per lockout
                 { slot: u64 LE, confirmation_count: u32 LE }
      root:      Option<Slot> = 0x00 | 0x01 + u64 LE
      hash:      Hash = 32 raw bytes
      timestamp: Option<UnixTimestamp> = 0x00 | 0x01 + i64 LE
    (There is NO epoch field in VoteStateUpdate; the processor takes the
    epoch from the Clock sysvar at execution time.)

  Legacy transaction message (for the voteTx vector):
    header (1 required sig, 0 readonly signed, 1 readonly unsigned)
    shortvec(3) keys: [authority, vote account, vote program]
    recent blockhash, shortvec(1) instructions:
      program_id_index 2, shortvec(2) accounts [1, 0] (vote, authority --
      the order of update_vote_state()'s account metas), shortvec(len) data.

Fixed inputs (test-only, valueless):
  authority seed  = 0x22*32 (same fixed seed as the gossip vectors)
  vote account    = 0x33*32
  vote program id = Vote111111111111111111111111111111111111111 (base58-decoded
                    below, not hand-typed as bytes)
  blockhash       = 0x44*32, update hash = 0xAA*32

The authority pubkey is derived from the seed with a pure-Python ed25519
implementation, self-checked against RFC 8032 section 7.1 TEST 1.
"""
import hashlib
import struct

# ---------------------------------------------------------------- ed25519 --
_q = 2**255 - 19
_d = (-121665 * pow(121666, _q - 2, _q)) % _q
_By = (4 * pow(5, _q - 2, _q)) % _q
_Bx = pow((_By * _By - 1) * pow(_d * _By * _By + 1, _q - 2, _q) % _q,
          (_q + 3) // 8, _q)
if _Bx & 1:
    _Bx = _q - _Bx  # base point x is even (RFC 8032 sign bit 0)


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


def pubkey(seed):
    h = hashlib.sha512(seed).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= (1 << 254)
    x, y = _mul((_Bx, _By), a)
    return (y | ((x & 1) << 255)).to_bytes(32, "little")


# RFC 8032 section 7.1, TEST 1 (empty message): secret -> public key.
assert pubkey(bytes.fromhex(
    "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
).hex() == "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"

# ----------------------------------------------------------------- base58 --
_ALPH = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58d(s):
    n = 0
    for c in s:
        n = n * 58 + _ALPH.index(c)
    pad = len(s) - len(s.lstrip("1"))
    b = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return b"\x00" * pad + b


VOTE_PROGRAM = b58d("Vote111111111111111111111111111111111111111")
assert len(VOTE_PROGRAM) == 32

# ---------------------------------------------------------------- vectors --
AUTHORITY_SEED = bytes([0x22] * 32)
AUTHORITY_PK = pubkey(AUTHORITY_SEED)
VOTE_ACCOUNT = bytes([0x33] * 32)
BLOCKHASH = bytes([0x44] * 32)
UPDATE_HASH = bytes([0xAA] * 32)


def vote_state_update(lockouts, root, hash_, timestamp):
    out = struct.pack("<I", 8)                    # UpdateVoteState discriminant
    out += struct.pack("<Q", len(lockouts))       # VecDeque length
    for slot, cc in lockouts:
        out += struct.pack("<Q", slot)            # Lockout.slot
        out += struct.pack("<I", cc)              # Lockout.confirmation_count
    if root is None:
        out += b"\x00"                            # root: None
    else:
        out += b"\x01" + struct.pack("<Q", root)  # root: Some(slot)
    out += hash_                                  # hash: 32 raw bytes
    if timestamp is None:
        out += b"\x00"                            # timestamp: None
    else:
        out += b"\x01" + struct.pack("<q", timestamp)
    return out


# Vector 1: two lockouts, root Some(99), no timestamp.
UPD_DATA_1 = vote_state_update([(100, 1), (101, 2)], 99, UPDATE_HASH, None)
assert len(UPD_DATA_1) == 78, len(UPD_DATA_1)

# Vector 2: one max-depth lockout, root None, timestamp Some(1700000000).
UPD_DATA_2 = vote_state_update([(7, 31)], None, bytes(32), 1700000000)
assert len(UPD_DATA_2) == 66, len(UPD_DATA_2)


def shortvec(n):
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


# Full expected message for voteTx carrying vector 1.
VOTE_MSG = b"".join([
    bytes([1, 0, 1]),                # header
    shortvec(3),                     # 3 account keys
    AUTHORITY_PK,                    # [0] authority: signer, fee payer
    VOTE_ACCOUNT,                    # [1] vote account: writable
    VOTE_PROGRAM,                    # [2] vote program: readonly
    BLOCKHASH,
    shortvec(1),                     # 1 instruction
    bytes([2]),                      # program_id_index
    shortvec(2), bytes([1, 0]),      # accounts: vote, authority (meta order)
    shortvec(len(UPD_DATA_1)),
    UPD_DATA_1,
])
assert len(VOTE_MSG) == 216, len(VOTE_MSG)

ARRAYS = {
    "updData1": UPD_DATA_1,
    "updData2": UPD_DATA_2,
    "voteMsg": VOTE_MSG,
    "voteProg": VOTE_PROGRAM,
    "authPk": AUTHORITY_PK,
}

out = []
out.append("-- GENERATED by scripts/gen_vote_expected.py -- do not edit by hand.")
out.append("namespace VE")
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
    out.append(f"def len_{name} : UInt64 := {len(data)}")
out.append("")
out.append("end VE")
print("\n".join(out))
