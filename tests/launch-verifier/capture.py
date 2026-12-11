#!/usr/bin/env python3
"""Offline normalizer for a finalized legacy/v0 Curve v2 browser launch witness."""
import base64, hashlib, json, sys
from pathlib import Path
ABC = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
CURVE = "Ce7VhHqg6URfPTLqQHafQuZ2GVjE7mbys2Tq2H8kHvxn"
GLOBAL = "8qZ3ESEj6cKEfRqm83sK9FKL6ErHWpSAqa1m47JcckHC"
SPL = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
SYSTEM = "11111111111111111111111111111111"
SIG = "4ECJAwAZue16qNH2mTmu4pA5m91QBosgkcxHtTxEZr6oD4qVwVMPxmPUKVnWDGQNvXWj4jjtAck4LoNVA6piE9Yp"
def require(p, why):
    if not p:
        raise ValueError(why)
def b58(raw):
    n, out = int.from_bytes(raw, "big"), ""
    while n:
        n, d = divmod(n, 58)
        out = ABC[d] + out
    return "1" * (len(raw) - len(raw.lstrip(b"\0"))) + out
def unb58(s):
    n = 0
    for c in s:
        n = 58*n + ABC.index(c)
    return b"\0" * (len(s)-len(s.lstrip("1"))) + n.to_bytes((n.bit_length()+7)//8, "big")
P = 2**255-19
D = -121665 * pow(121666,-1,P) % P
def on_curve(raw):
    y = int.from_bytes(raw,"little") & (2**255-1)
    y %= P
    denominator = (D*y*y+1) % P
    if denominator == 0:
        return False
    x2 = (y*y-1)*pow(denominator,-1,P) % P
    return x2 == 0 or pow(x2,(P-1)//2,P) == 1
def custody_pda(curve):
    for bump in range(255,-1,-1):
        h = hashlib.sha256(b"cust"+unb58(curve)+bytes([bump])+unb58(CURVE)+b"ProgramDerivedAddress").digest()
        if not on_curve(h):
            return b58(h), bump
    raise ValueError("no valid custody PDA")
def decode(raw):
    i = 0
    def get(n):
        nonlocal i
        require(i+n <= len(raw), "truncated transaction")
        i += n
        return raw[i-n:i]
    def small():
        n = 0
        for s in (0,7,14):
            b = get(1)[0]
            n |= (b & 127) << s
            if b < 128:
                require(n < 65536 and (s == 0 or b), "non-canonical compact-u16")
                return n
        raise ValueError("bad compact-u16")
    signatures = [b58(get(64)) for _ in range(small())]
    n = get(1)[0]
    versioned = n == 128
    if versioned: n = get(1)[0]
    rs, ru = get(2)
    require(n < 128 and n == len(signatures) and n > rs, "unsupported message or bad signer header")
    keys = [b58(get(32)) for _ in range(small())]
    require(n <= len(keys) and ru <= len(keys)-n and len(set(keys)) == len(keys), "bad account list")
    get(32)
    instructions = []
    for _ in range(small()):
        program = get(1)[0]
        accounts = list(get(small()))
        data = get(small())
        require(max([program]+accounts) < len(keys), "bad account index")
        instructions.append((program, accounts, data))
    if versioned: require(small() == 0, "address lookup tables unsupported")
    require(i == len(raw), "trailing bytes; only legacy messages supported")
    return signatures, keys, n, rs, ru, instructions

def main():
    left, right = [json.loads(Path(p).read_text())["result"] for p in sys.argv[1:3]]
    require(left == right and left and left["meta"]["err"] is None, "RPC evidence disagrees or transaction failed")
    require(left["version"] in ("legacy", 0), "unsupported message version")
    raw = base64.b64decode(left["transaction"][0], validate=True)
    sigs, keys, n, rs, ru, ixs = decode(raw)
    require(sigs[0] == SIG, "wrong fixture signature")
    candidates = [(i,a,d) for i,(p,a,d) in enumerate(ixs) if keys[p] == CURVE and d[:1] == b"\x01"]
    require(len(candidates) == 1, "expected one top-level create")
    i, a, data = candidates[0]
    require(len(a) == 8 and len(data) == 2, "wrong CreateCurve shape")
    curve, glob, creator, mint, custody, authority, system, token = a
    # Historical balance metadata is an RPC witness, not signed transaction data.
    records = [b for b in left["meta"]["postTokenBalances"] if b["accountIndex"] == custody]
    require(len(records) == 1, "missing or duplicate custody balance record")
    b = records[0]
    require((keys[authority], data[1]) == custody_pda(keys[curve]), "canonical custody PDA mismatch")
    print(json.dumps(dict(slot=left["slot"], instructionIndex=i, transactionSha256=hashlib.sha256(raw).hexdigest(),
        signature=SIG, program=CURVE, globalAccount=keys[glob], curve=keys[curve], creator=keys[creator], mint=keys[mint],
        custody=keys[custody], authority=keys[authority], system=keys[system], tokenProgram=keys[token],
        custodyMint=b["mint"], custodyOwner=b["owner"], custodyProgram=b["programId"], bump=data[1],
        accountsDistinct=len(set(a))==8, signerKeys=keys[:n], writableKeys=keys[:n-rs]+keys[n:len(keys)-ru],
        leanVanity=keys[mint].endswith("LEAN")),indent=2))
if __name__ == "__main__":
    main()
