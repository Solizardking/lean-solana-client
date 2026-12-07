#!/usr/bin/env python3
"""Read-only on-chain attestation: does a deployed BPF Upgradeable Loader
program match the build a proof (or audit) claims it is?

For each program in a pin file (attest/*.json) this reads chain state over
JSON-RPC and reports:

  * the program account: owner must be BPFLoaderUpgradeab1e11111111111111111111111,
    state tag 2 (Program), and it names its ProgramData account;
  * the ProgramData account: state tag 3, last-deploy slot, upgrade
    authority (Option<Pubkey>: None = frozen), and the ELF that follows the
    45-byte header;
  * the ELF's sha256, measured two ways, because ProgramData is zero-padded
    past the uploaded file:
      elf_header  bytes [0, end of the section header table)  -- e_shoff +
                  e_shnum * e_shentsize, the exact length of a normal sBPF ELF
      trimmed     trailing zero bytes stripped (the convention solana-verify
                  uses); equals elf_header unless the ELF itself ends in 0x00
    A pin matches if either hash equals it; the report says which.

Account data is fetched as base64 and parsed here (not via the RPC's
jsonParsed), and nothing is ever signed or sent: getSlot and getAccountInfo
only. Standard library only.

  python3 scripts/attest_programs.py attest/percolator-mainnet.json
  python3 scripts/attest_programs.py PINS.json --rpc URL --json
  python3 scripts/attest_programs.py --selftest      # offline parser checks

Exit 0: every program matches its pin and (if the pin file sets
expect_frozen) has no upgrade authority. 1: any mismatch. 2: error.
"""
import argparse, base64, hashlib, json, struct, sys, time, urllib.request

B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
UPGRADEABLE_LOADER = "BPFLoaderUpgradeab1e11111111111111111111111"


def b58encode(b):
    n, out = int.from_bytes(b, "big"), ""
    while n:
        n, r = divmod(n, 58)
        out = B58[r] + out
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + out


def rpc(url, method, params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    req = urllib.request.Request(url, body, {"content-type": "application/json",
                                             "user-agent": "lean-solana-client-attest"})
    r = json.load(urllib.request.urlopen(req, timeout=60))
    if "error" in r:
        raise RuntimeError(f"{method}: {r['error']}")
    return r["result"]


def account(url, key, slot_floor=0):
    v = rpc(url, "getAccountInfo", [key, {"encoding": "base64", "commitment": "finalized",
                                          "minContextSlot": slot_floor}])
    if v["value"] is None:
        return None, v["context"]["slot"]
    return v["value"], v["context"]["slot"]


def parse_program(data):
    """UpgradeableLoaderState::Program = u32 tag 2 | programdata Pubkey."""
    if len(data) < 36 or struct.unpack_from("<I", data, 0)[0] != 2:
        raise ValueError("not an upgradeable-loader Program account")
    return b58encode(data[4:36])


def parse_programdata(data):
    """UpgradeableLoaderState::ProgramData = u32 tag 3 | u64 slot |
    Option<Pubkey> (1 + 32 bytes, always reserved) | ELF bytes."""
    if len(data) < 45 or struct.unpack_from("<I", data, 0)[0] != 3:
        raise ValueError("not an upgradeable-loader ProgramData account")
    slot = struct.unpack_from("<Q", data, 4)[0]
    authority = b58encode(data[13:45]) if data[12] == 1 else None
    if data[12] not in (0, 1):
        raise ValueError(f"bad Option tag {data[12]}")
    return slot, authority, data[45:]


def elf_lengths(elf):
    if elf[:4] != b"\x7fELF" or elf[4] != 2:
        raise ValueError("ProgramData does not hold an ELF64 file")
    shoff = struct.unpack_from("<Q", elf, 0x28)[0]
    shentsize, shnum = struct.unpack_from("<HH", elf, 0x3A)
    header_len = shoff + shentsize * shnum
    if header_len > len(elf):
        raise ValueError("section header table runs past the account")
    trimmed_len = len(elf.rstrip(b"\0"))
    return header_len, trimmed_len


def attest(url, pins):
    slot0 = rpc(url, "getSlot", [{"commitment": "finalized"}])
    rows = []
    for p in pins["programs"]:
        row = {"name": p["name"], "program_id": p["program_id"], "pin": p.get("pin_name"),
               "pinned_sha256": p["pinned_sha256"]}
        try:
            acct, s = account(url, p["program_id"], slot0)
            if acct is None:
                raise ValueError("program account not found")
            if acct["owner"] != UPGRADEABLE_LOADER:
                raise ValueError(f"owner is {acct['owner']}, not the upgradeable loader")
            pd = parse_program(base64.b64decode(acct["data"][0]))
            pdacct, s2 = account(url, pd, slot0)
            if pdacct is None or pdacct["owner"] != UPGRADEABLE_LOADER:
                raise ValueError("ProgramData account missing or not loader-owned")
            deploy_slot, authority, elf = parse_programdata(base64.b64decode(pdacct["data"][0]))
            hl, tl = elf_lengths(elf)
            h_hdr = hashlib.sha256(elf[:hl]).hexdigest()
            h_trim = hashlib.sha256(elf[:tl]).hexdigest()
            match = ("elf_header" if h_hdr == p["pinned_sha256"] else
                     "trimmed" if h_trim == p["pinned_sha256"] else None)
            frozen = authority is None
            row.update(programdata=pd, read_at_slot=max(s, s2), last_deploy_slot=deploy_slot,
                       upgrade_authority=authority, frozen=frozen,
                       elf_len_header=hl, elf_len_trimmed=tl, account_elf_space=len(elf),
                       sha256_elf_header=h_hdr, sha256_trimmed=h_trim, matched_by=match,
                       hash_matches=match is not None,
                       ok=match is not None and (frozen or not pins.get("expect_frozen", False)))
        except Exception as e:  # report and keep going: one bad row must not hide the others
            row.update(ok=False, error=f"{type(e).__name__}: {e}")
        rows.append(row)
    return {"rpc": url, "finalized_slot_at_start": slot0,
            "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "pins_source": pins.get("source"), "expect_frozen": pins.get("expect_frozen", False),
            "programs": rows, "all_ok": all(r["ok"] for r in rows)}


def show(rep):
    print(f"attestation  rpc={rep['rpc']}  finalized slot {rep['finalized_slot_at_start']}  {rep['utc']}")
    print(f"pins         {rep['pins_source']}")
    for r in rep["programs"]:
        if "error" in r:
            print(f"ERROR {r['name']:<22} {r['program_id']}: {r['error']}")
            continue
        print(f"{'OK  ' if r['ok'] else 'FAIL'} {r['name']:<22} {r['program_id']}")
        if r["hash_matches"]:
            print(f"     bytecode  matches {r['pin']} ({r['matched_by']} length, {r['elf_len_header']} B)")
        else:
            print(f"     bytecode  DIFFERS from {r['pin']} {r['pinned_sha256'][:16]}...")
            print(f"               chain sha256 {r['sha256_elf_header']} ({r['elf_len_header']} B by ELF header)")
            if r["sha256_trimmed"] != r["sha256_elf_header"]:
                print(f"               chain sha256 {r['sha256_trimmed']} ({r['elf_len_trimmed']} B zero-trimmed)")
        print(f"     deployed  slot {r['last_deploy_slot']}  (read at slot {r['read_at_slot']})")
        print(f"     authority {'none: frozen' if r['frozen'] else 'LIVE ' + r['upgrade_authority']}")
    print("RESULT", "all programs match their pins" + (" and are frozen" if rep["expect_frozen"] else "")
          if rep["all_ok"] else "at least one program does NOT match its pin or is not frozen")


def selftest():
    """Offline checks of the parsers on synthetic accounts."""
    pd_key = bytes(range(32))
    prog = struct.pack("<I", 2) + pd_key
    assert parse_program(prog) == b58encode(pd_key)
    # minimal ELF64: header claims a 2-entry section table of 64 B at 0x80
    elf = bytearray(0x80 + 128)
    elf[:5] = b"\x7fELF\x02"
    struct.pack_into("<Q", elf, 0x28, 0x80)
    struct.pack_into("<HH", elf, 0x3A, 64, 2)
    elf[-1] = 7                                   # last byte non-zero
    for auth in (None, bytes([9] * 32)):
        hdr = struct.pack("<IQ", 3, 123456) + (b"\x01" + auth if auth else b"\x00" + bytes(32))
        slot, a, body = parse_programdata(hdr + bytes(elf) + bytes(500))
        assert slot == 123456 and a == (b58encode(auth) if auth else None)
        assert elf_lengths(body) == (len(elf), len(elf))
    elf[-1] = 0                                   # ELF ending in zero: trimmed is shorter
    _, _, body = parse_programdata(struct.pack("<IQ", 3, 1) + bytes(33) + bytes(elf) + bytes(9))
    hl, tl = elf_lengths(body)
    assert hl == len(elf) and tl < hl
    assert b58encode(bytes(32)) == "1" * 32
    print("selftest PASS")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("pins", nargs="?")
    ap.add_argument("--rpc", default="https://api.mainnet-beta.solana.com")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        selftest()
        return 0
    if not a.pins:
        ap.error("pins file required")
    try:
        rep = attest(a.rpc, json.load(open(a.pins)))
    except Exception as e:
        print(f"ERROR {type(e).__name__}: {e}", file=sys.stderr)
        return 2
    print(json.dumps(rep, indent=2)) if a.json else show(rep)
    return 0 if rep["all_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
