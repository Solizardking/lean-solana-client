#!/usr/bin/env python3
"""Mainnet vote submission loop for the Lean Solana client validator.

Drives out/lsc-vote (build with scripts/build_vote.sh): fetches cluster
state over the owner's Helius mainnet RPC helper, reconciles the local
Tower mirror against the on-chain vote account, builds the decision
record, lets the Lean binary decide + sign, and (only when explicitly
armed) submits and confirms the transaction.

Fail-closed throughout: any RPC disagreement, tower/on-chain mismatch,
stale blockhash, unparseable account, or low fee balance skips the vote
and logs — nothing is ever forced.

Arming: sending requires BOTH the --live flag and the environment
variable LEAN_VOTE_LIVE=1. Default is dry-run: the signed transaction
is built and its signature shown, but nothing is submitted and the
local tower is not advanced.

Fly: deploy/vote/ runs this with HELIUS_RPC_URL (direct JSON-RPC),
LEAN_WALLETS_DIR (tmpfs) and LEAN_VOTE_STATE_DIR (volume) set; see
deploy/vote/README.md.

Secrets: the identity/vote seeds are read from the wallet files
in-process and piped to the Lean binary over stdin only. They are never
printed, logged, written to the state directory, or passed in argv.

State: ~/.vulcan/lean-vote-state/ (0700) — tower.json (local mirror),
forks.json (slot -> [parent, blockhash] cache; parents are immutable),
vote-loop.log. Writes are atomic (tmp + rename).

Usage:
    vote_loop.py status                 read-only report
    vote_loop.py init [--live]          create + initialize vote account
    vote_loop.py run [--live]           one vote cycle
    vote_loop.py run --loop 10 --sleep 20 [--live]
"""
import base64
import json
import os
import struct
import subprocess
import sys
import time
import urllib.request

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RPC_HELPER = os.path.expanduser("~/workspace/solana-rpc/helius_mainnet_rpc.py")
LSC_VOTE = os.path.join(REPO, "out", "lsc-vote")
# Overridable for the Fly image (deploy/vote/): wallets live on tmpfs, the
# tower state on the mounted volume.
WALLETS = os.environ.get("LEAN_WALLETS_DIR") \
    or os.path.expanduser("~/.vulcan/wallets")
STATE_DIR = os.environ.get("LEAN_VOTE_STATE_DIR") \
    or os.path.expanduser("~/.vulcan/lean-vote-state")
IDENTITY_PK = "8iFRYZ4HFy8ehaSSNDz5ADob2hjWMUsLg62aQysU52m9"
VOTE_PK = "5Ro2MvJRW6wx4hFtD1NzAqSug1m1p8xBh8dd9vhXvHRf"
VOTE_RENT_LAMPORTS = 27076800          # 3762 B; live minimum is 19,761,200 (2026-12-05), excess stays in the account
COMMISSION = 100
# 0.05 SOL runway floor: stop voting. Overridable (never lower than rent).
MIN_IDENTITY_BALANCE = int(os.environ.get("LEAN_MIN_IDENTITY_LAMPORTS",
                                          "50000000"))
# ---- mainnet safety guards (MAINNET-READINESS.md section 5) ----
# Hard spend cap: total lamports this loop may ever spend on fees + rent,
# summed across restarts in STATE_DIR/spend.json. Default 0.25 SOL out of
# the dev's 2.05 SOL budget. Exceeding it fails closed before sending.
SPEND_CAP_LAMPORTS = int(os.environ.get("LEAN_SPEND_CAP_LAMPORTS",
                                        "250000000"))
MAX_SENDS_PER_HOUR = int(os.environ.get("LEAN_MAX_SENDS_PER_HOUR", "200"))
FEE_PER_SIGNATURE = 5000               # protocol base fee, lamports
# Kill switch: if this file exists (or LEAN_VOTE_KILL=1) nothing is sent.
KILL_FILE = os.environ.get("LEAN_KILL_FILE") or os.path.join(
    os.environ.get("LEAN_VOTE_STATE_DIR")
    or os.path.expanduser("~/.vulcan/lean-vote-state"), "KILL")
MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
EXPECTED_GENESIS = os.environ.get("LEAN_EXPECTED_GENESIS", MAINNET_GENESIS)
STAKE_SCALE = 1_000_000                # stake units passed to the binary

_ALPH = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58d(s):
    n = 0
    for c in s:
        n = n * 58 + _ALPH.index(c)
    pad = len(s) - len(s.lstrip("1"))
    b = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return b"\x00" * pad + b


def b58e(b):
    n = int.from_bytes(b, "big")
    out = ""
    while n:
        n, r = divmod(n, 58)
        out = _ALPH[r] + out
    pad = len(b) - len(b.lstrip(b"\x00"))
    return "1" * pad + (out or "1" * (1 if not b else 0))


VOTE_PROGRAM = b58d("Vote111111111111111111111111111111111111111")
RENT_SYSVAR = b58d("SysvarRent111111111111111111111111111111111")
CLOCK_SYSVAR = b58d("SysvarC1ock11111111111111111111111111111111")
SLOTHASHES_SYSVAR = "SysvarS1otHashes111111111111111111111111111"

# ------------------------------------------------------------- logging --
def log(msg):
    line = "%s %s" % (time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), msg)
    print(line, flush=True)
    try:
        os.makedirs(STATE_DIR, mode=0o700, exist_ok=True)
        with open(os.path.join(STATE_DIR, "vote-loop.log"), "a") as f:
            f.write(line + "\n")
    except OSError:
        pass


class FailClosed(Exception):
    pass


# ----------------------------------------------------------------- RPC --
def _rpc_direct(url, method, params):
    """JSON-RPC straight to HELIUS_RPC_URL (the Fly path). The URL embeds
    the API key, so it is never put in a log line or an error message."""
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method,
                       "params": params}).encode()
    req = urllib.request.Request(
        url, data=body, headers={"content-type": "application/json"})
    with urllib.request.urlopen(req, timeout=45) as r:
        return json.loads(r.read())


def _rpc_urls():
    """Primary HELIUS_RPC_URL first, then the optional fallback RPC_URL. Both
    embed API keys, so neither is ever logged."""
    return [u for u in (os.environ.get("HELIUS_RPC_URL"),
                        os.environ.get("RPC_URL")) if u]


def rpc(method, params):
    """One call over mainnet RPC. Each configured URL (HELIUS_RPC_URL, then the
    fallback RPC_URL) gets one try per attempt; transport failures, HTTP 429
    and 5xx fall through to the next URL, two attempts in all. A JSON-RPC
    `error` object is an answer, not an outage, and fails closed at once.
    With no URL set the owner's local Helius helper is used."""
    urls = _rpc_urls()
    for attempt in (1, 2):
        if urls:
            last = "no url"
            for url in urls:
                try:
                    resp = _rpc_direct(url, method, params)
                except Exception as e:  # transport/HTTP/JSON failure; no URL in msg
                    last = type(e).__name__
                    if hasattr(e, "code"):
                        last += " %s" % e.code
                    continue
                if isinstance(resp, dict) and "error" in resp:
                    raise FailClosed("RPC %s error: %s" % (method, resp["error"]))
                return resp.get("result", resp) if isinstance(resp, dict) \
                    else resp
            if attempt == 2:
                raise FailClosed("RPC %s failed on all %d endpoint(s): %s"
                                 % (method, len(urls), last))
            continue
        try:
            p = subprocess.run(
                [sys.executable, RPC_HELPER, "--method", method,
                 "--params", json.dumps(params)],
                capture_output=True, text=True, timeout=45)
        except subprocess.TimeoutExpired:
            if attempt == 2:
                raise FailClosed("RPC %s timed out" % method)
            continue
        if p.returncode != 0:
            if attempt == 2:
                raise FailClosed("RPC %s failed: %s"
                                 % (method, p.stderr.strip()[:200]))
            continue
        try:
            resp = json.loads(p.stdout)
        except json.JSONDecodeError:
            raise FailClosed("RPC %s: unparseable response" % method)
        if isinstance(resp, dict) and "error" in resp:
            raise FailClosed("RPC %s error: %s" % (method, resp["error"]))
        return resp.get("result", resp) if isinstance(resp, dict) else resp
    raise FailClosed("RPC %s: unreachable" % method)


def account_data(pubkey):
    r = rpc("getAccountInfo", [pubkey, {"encoding": "base64"}])
    v = r.get("value") if isinstance(r, dict) else None
    if v is None:
        return None, None
    return base64.b64decode(v["data"][0]), v


# -------------------------------------------------------------- wallets --
# Pure-Python ed25519 pubkey derivation (same construction as the test
# fixture generators) — used ONLY to verify the wallet file's stated
# pubkey matches its seed before the seed is trusted.
_Q = 2**255 - 19
_D = (-121665 * pow(121666, _Q - 2, _Q)) % _Q
_BY = (4 * pow(5, _Q - 2, _Q)) % _Q
_BX = pow((_BY * _BY - 1) * pow(_D * _BY * _BY + 1, _Q - 2, _Q) % _Q,
          (_Q + 3) // 8, _Q)
if _BX & 1:
    _BX = _Q - _BX


def _ed_add(P, Q):
    x1, y1 = P
    x2, y2 = Q
    t = _D * x1 * x2 * y1 * y2 % _Q
    return ((x1 * y2 + x2 * y1) * pow(1 + t, _Q - 2, _Q) % _Q,
            (y1 * y2 + x1 * x2) * pow(1 - t, _Q - 2, _Q) % _Q)


def _ed_mul(P, e):
    R = (0, 1)
    while e:
        if e & 1:
            R = _ed_add(R, P)
        P = _ed_add(P, P)
        e >>= 1
    return R


def pubkey_of_seed(seed):
    import hashlib
    h = hashlib.sha512(seed).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= (1 << 254)
    x, y = _ed_mul((_BX, _BY), a)
    return (y | ((x & 1) << 255)).to_bytes(32, "little")


def load_wallet(name, expected_pk):
    """Accepts both the solana-keygen format (JSON array of 64 bytes) and
    the older vulcan object ({"public_key": ..., "secret": [64 bytes]})."""
    path = os.path.join(WALLETS, name + ".json")
    with open(path) as f:
        w = json.load(f)
    if isinstance(w, dict):
        if w.get("public_key") != expected_pk:
            raise FailClosed("%s: pubkey mismatch with the recorded identity"
                             % name)
        w = w["secret"]
    if not isinstance(w, list):
        raise FailClosed("%s: malformed wallet file" % name)
    secret = bytes(w)
    if len(secret) != 64:
        raise FailClosed("%s: malformed secret field" % name)
    if secret[32:64] != b58d(expected_pk):
        raise FailClosed("%s: pubkey mismatch with the recorded identity"
                         % name)
    seed = secret[:32]
    if pubkey_of_seed(seed) != b58d(expected_pk):
        raise FailClosed("%s: seed does not derive the recorded pubkey"
                         % name)
    return seed


# ---------------------------------------------------------------- state --
def state_path(name):
    return os.path.join(STATE_DIR, name)


def load_json(name, default):
    try:
        with open(state_path(name)) as f:
            return json.load(f)
    except (OSError, json.JSONDecodeError):
        return default


def save_json(name, obj):
    """Atomic + durable: write tmp, fsync it, rename, fsync the directory.
    The tower must survive a power cut / machine kill in a state no older
    than the last vote that was sent, or a restart could vote against its
    own lockouts."""
    os.makedirs(STATE_DIR, mode=0o700, exist_ok=True)
    tmp = state_path(name + ".tmp")
    with open(tmp, "w") as f:
        json.dump(obj, f)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, state_path(name))
    try:
        dfd = os.open(STATE_DIR, os.O_RDONLY)
        try:
            os.fsync(dfd)
        finally:
            os.close(dfd)
    except OSError:
        pass


def tower_block_bytes(tower):
    out = struct.pack("<QQQQ", tower["root_flag"], tower["root"],
                      len(tower["lockouts"]), tower["last_voted"])
    cells = list(tower["lockouts"]) + [[0, 0]] * (31 - len(tower["lockouts"]))
    for s, cc in cells:
        out += struct.pack("<QQ", s, cc)
    assert len(out) == 528
    return out


def tower_from_block(data):
    rf, root, n, last = struct.unpack_from("<QQQQ", data, 0)
    locks = []
    for i in range(n):
        s, cc = struct.unpack_from("<QQ", data, 32 + 16 * i)
        locks.append([s, cc])
    return {"root_flag": rf, "root": root, "last_voted": last,
            "lockouts": locks}


def fresh_tower():
    return {"root_flag": 1, "root": 0, "last_voted": 0, "lockouts": []}


def record_py(tower, slot):
    """Python mirror of the Tower recording rules (for stake inputs)."""
    if slot <= tower["last_voted"]:
        return 0
    locks = [list(x) for x in tower["lockouts"]]
    while locks and locks[-1][0] + (1 << locks[-1][1]) < slot:
        locks.pop()
    code = 1
    root = tower["root"]
    if len(locks) == 31:
        root = locks.pop(0)[0]
        code = 2
    locks.append([slot, 1])
    n = len(locks)
    for i in range(n):
        if n > i + locks[i][1]:
            locks[i][1] += 1
    tower["root"] = root
    tower["lockouts"] = locks
    tower["last_voted"] = slot
    return code


# ------------------------------------------------------- account parses --
def parse_vote_state(data):
    if data is None or len(data) < 77:
        raise FailClosed("vote account data too short")
    version = struct.unpack_from("<I", data, 0)[0]
    if version != 1:
        raise FailClosed("vote account: unexpected state version %d"
                         % version)
    node = data[4:36]
    off = 69
    n = struct.unpack_from("<Q", data, off)[0]
    off += 8
    if n > 31 or len(data) < off + 12 * n + 1:
        raise FailClosed("vote account: implausible lockout count %d" % n)
    locks = []
    for _ in range(n):
        s = struct.unpack_from("<Q", data, off)[0]
        cc = struct.unpack_from("<I", data, off + 8)[0]
        off += 12
        locks.append([s, cc])
    flag = data[off]
    off += 1
    root = 0
    root_flag = 0
    if flag == 1:
        root = struct.unpack_from("<Q", data, off)[0]
        root_flag = 1
    elif flag != 0:
        raise FailClosed("vote account: bad root option tag")
    return {"node": node, "lockouts": locks, "root": root,
            "root_flag": root_flag}


def parse_slothashes(data, cluster_slot):
    if data is None or len(data) < 8:
        raise FailClosed("SlotHashes sysvar unreadable")
    n = struct.unpack_from("<Q", data, 0)[0]
    if n == 0 or n > 512 or len(data) < 8 + 40 * n:
        raise FailClosed("SlotHashes: implausible entry count %d" % n)
    entries = []
    off = 8
    for _ in range(n):
        s = struct.unpack_from("<Q", data, off)[0]
        entries.append((s, data[off + 8:off + 40]))
        off += 40
    entries.sort(key=lambda e: e[0], reverse=True)
    newest = entries[0][0]
    # the sysvar records slots as blocks are produced, while getSlot
    # defaults to finalized — the newest entry legitimately runs ahead
    # by a few dozen slots; anything beyond that means a bad parse
    if newest > cluster_slot + 64 or cluster_slot - newest > 1000:
        raise FailClosed("SlotHashes newest slot %d vs cluster slot %d: "
                         "parse suspect" % (newest, cluster_slot))
    return entries


# ------------------------------------------------------------ fork data --
def is_ancestor(forks, anc, slot):
    cur = slot
    for _ in range(512):
        if cur == anc:
            return True
        if cur < anc or str(cur) not in forks:
            return False
        cur = forks[str(cur)][0]
    return False


def ensure_chain(forks, cand, floor_slot):
    """Guarantee the fork cache holds every parent link from the
    candidate down to floor_slot (cache hits are free; at most 600
    getBlock fetches). False = chain incomplete = fail-closed."""
    slot = cand
    fetches = 0
    while slot > floor_slot:
        if str(slot) in forks:
            slot = forks[str(slot)][0]
            continue
        if fetches >= 600:
            return False
        r = rpc("getBlock", [slot, {"encoding": "json",
                                    "transactionDetails": "none",
                                    "rewards": False,
                                    "maxSupportedTransactionVersion": 0}])
        if not r or "parentSlot" not in r or "blockhash" not in r:
            return False
        forks[str(slot)] = [r["parentSlot"], r["blockhash"]]
        slot = r["parentSlot"]
        fetches += 1
    return True


def chain_records(forks, cand, floor_slot, hash_by_slot):
    """The candidate's ancestor chain as (slot, parent, bank hash)
    records, candidate first — the only fork data the binary needs.
    Hashes come from the SlotHashes sysvar (bank hashes); the binary
    only walks slot/parent links, the hash field is informational."""
    out = []
    slot = cand
    while True:
        parent = forks[str(slot)][0]
        out.append((slot, parent, hash_by_slot.get(slot, bytes(32))))
        if parent <= floor_slot or parent == slot:
            return out
        slot = parent


def stake_inputs(forks, post_tower, cand, last_voted):
    """(forkStake8, forkStake4, totalStake, switchStake) in lamports,
    from getVoteAccounts. Unknown ancestry counts AGAINST the fork
    (conservative: thresholds get stricter, never looser)."""
    r = rpc("getVoteAccounts", [])
    accounts = (r.get("current", []) + r.get("delinquent", []))
    total = sum(a["activatedStake"] for a in accounts)

    def nth_lockout_slot(depth):
        locks = post_tower["lockouts"]
        if len(locks) <= depth:
            return None
        return locks[len(locks) - 1 - depth][0]

    def fork_stake(depth):
        s = nth_lockout_slot(depth)
        if s is None:
            return total
        out = 0
        for a in accounts:
            lv = a["lastVote"]
            if lv == s or is_ancestor(forks, s, lv):
                out += a["activatedStake"]
        return out

    other = 0
    for a in accounts:
        lv = a["lastVote"]
        on_ours = (lv == cand or lv == last_voted
                   or is_ancestor(forks, lv, cand)
                   or is_ancestor(forks, cand, lv))
        if not on_ours:
            other += a["activatedStake"]
    return fork_stake(8), fork_stake(4), total, other


# ------------------------------------------------------------- lsc-vote --
def run_binary(record):
    p = subprocess.run([LSC_VOTE], input=record, capture_output=True,
                       timeout=60)
    if p.returncode != 0:
        raise FailClosed("lsc-vote exited %d" % p.returncode)
    out = {}
    for line in p.stdout.decode().strip().splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            out[k] = v
    if "decision" not in out:
        raise FailClosed("lsc-vote produced no decision")
    return out


def send_and_confirm(tx_bytes):
    sig = b58e(tx_bytes[1:65])
    rpc("sendTransaction", [base64.b64encode(tx_bytes).decode(),
                            {"skipPreflight": False,
                             "preflightCommitment": "confirmed"}])
    for _ in range(30):
        r = rpc("getSignatureStatuses", [[sig],
                                         {"searchTransactionHistory": True}])
        vals = r.get("value", []) if isinstance(r, dict) else []
        if vals and vals[0]:
            if vals[0].get("err"):
                raise FailClosed("transaction %s failed on-chain: %s"
                                 % (sig, vals[0]["err"]))
            if vals[0].get("confirmationStatus") in ("confirmed",
                                                     "finalized"):
                return sig
        time.sleep(2)
    raise FailClosed("transaction %s not confirmed in 60s" % sig)


def armed(live_flag):
    return bool(live_flag and os.environ.get("LEAN_VOTE_LIVE") == "1")


# ------------------------------------------------------ safety guards --
def consensus_mode():
    """'alpenglow' when the cluster has an Alpenglow genesis certificate,
    'tower' when getAgGenesisCert returns null, 'unknown' otherwise."""
    try:
        cert = rpc("getAgGenesisCert", [])
    except FailClosed:
        return "unknown"
    return "tower" if cert is None else "alpenglow"


def _spend():
    sp = load_json("spend.json", {"lamports": 0, "sends": []})
    sp.setdefault("lamports", 0)
    sp.setdefault("sends", [])
    return sp


def preflight_send(est_lamports, what):
    """Every guard that must pass before ANY transaction leaves this
    process. Raises FailClosed; never downgrades silently to dry-run."""
    if os.environ.get("LEAN_VOTE_KILL") == "1" or os.path.exists(KILL_FILE):
        raise FailClosed("kill switch engaged (%s / LEAN_VOTE_KILL); "
                         "%s not sent" % (KILL_FILE, what))
    gh = rpc("getGenesisHash", [])
    if gh != EXPECTED_GENESIS:
        raise FailClosed("RPC genesis %s != expected %s; refusing %s"
                         % (gh, EXPECTED_GENESIS, what))
    mode = consensus_mode()
    if mode != "tower":
        # Since SIMD-0138 (mainnet epoch 656) UpdateVoteState is rejected
        # with InvalidInstructionData, and since Alpenglow (mainnet epoch
        # 1064, Oct 21 2026) votes are not transactions at all. Sending
        # would only burn fees.
        raise FailClosed("cluster consensus is %r: vote transactions are "
                         "obsolete here; refusing %s (see "
                         "MAINNET-READINESS.md)" % (mode, what))
    sp = _spend()
    if sp["lamports"] + est_lamports > SPEND_CAP_LAMPORTS:
        raise FailClosed("spend cap: %d spent + %d for %s > cap %d lamports"
                         % (sp["lamports"], est_lamports, what,
                            SPEND_CAP_LAMPORTS))
    now = time.time()
    recent = [t for t in sp["sends"] if now - t < 3600]
    if len(recent) >= MAX_SENDS_PER_HOUR:
        raise FailClosed("rate limit: %d sends in the last hour (max %d)"
                         % (len(recent), MAX_SENDS_PER_HOUR))
    bal = rpc("getBalance", [IDENTITY_PK])
    bal = bal["value"] if isinstance(bal, dict) else bal
    if bal - est_lamports < MIN_IDENTITY_BALANCE:
        raise FailClosed("identity balance %d - %d would fall below floor "
                         "%d; refusing %s" % (bal, est_lamports,
                                              MIN_IDENTITY_BALANCE, what))


def record_spend(lamports):
    sp = _spend()
    now = time.time()
    sp["lamports"] += lamports
    sp["sends"] = [t for t in sp["sends"] if now - t < 3600] + [now]
    save_json("spend.json", sp)


_LOCK_FD = None


def single_instance_lock():
    """Two loops with one identity would equivocate. flock the state dir;
    a second process fails closed."""
    global _LOCK_FD
    import fcntl
    os.makedirs(STATE_DIR, mode=0o700, exist_ok=True)
    _LOCK_FD = os.open(state_path("vote-loop.lock"),
                       os.O_CREAT | os.O_RDWR, 0o600)
    try:
        fcntl.flock(_LOCK_FD, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        raise FailClosed("another vote_loop holds %s; refusing to run two "
                         "voters on one identity" % state_path("vote-loop.lock"))


# -------------------------------------------------------------- commands --
def cmd_status():
    slot = rpc("getSlot", [])
    bal = rpc("getBalance", [IDENTITY_PK])
    bal = bal["value"] if isinstance(bal, dict) else bal
    data, info = account_data(VOTE_PK)
    tower = load_json("tower.json", None)
    print("cluster slot:        %d" % slot)
    print("identity:            %s" % IDENTITY_PK)
    print("identity balance:    %d lamports (%.4f SOL)"
          % (bal, bal / 1e9))
    print("vote account:        %s" % VOTE_PK)
    if data is None:
        print("vote account state:  NOT CREATED")
    else:
        vs = parse_vote_state(data)
        print("vote account state:  owner=%s node_match=%s lockouts=%s "
              "root=%s" % (info["owner"],
                           vs["node"] == b58d(IDENTITY_PK),
                           vs["lockouts"], vs["root"]))
    print("local tower:         %s" % (tower if tower else "none"))
    print("consensus:           %s" % consensus_mode())
    print("spent so far:        %d lamports (cap %d)"
          % (_spend()["lamports"], SPEND_CAP_LAMPORTS))
    print("kill switch:         %s" % ("ENGAGED" if os.path.exists(KILL_FILE)
                                       or os.environ.get("LEAN_VOTE_KILL") == "1"
                                       else "off"))
    return 0


def cmd_init(live_flag):
    data, _ = account_data(VOTE_PK)
    if data is not None:
        log("init: vote account already exists on-chain; nothing to do")
        return 0
    bal = rpc("getBalance", [IDENTITY_PK])
    bal = bal["value"] if isinstance(bal, dict) else bal
    need = VOTE_RENT_LAMPORTS + 10000
    if bal < need:
        log("init: identity balance %d < required %d (rent + fees); "
            "fund %s first" % (bal, need, IDENTITY_PK))
        return 2
    bh = rpc("getLatestBlockhash", [])["value"]
    payer_seed = load_wallet("lean-validator", IDENTITY_PK)
    vote_seed = load_wallet("lean-vote", VOTE_PK)
    rec = bytearray(216)
    struct.pack_into("<Q", rec, 0, 0)
    rec[8:40] = payer_seed
    rec[40:72] = vote_seed
    rec[72:104] = VOTE_PROGRAM
    rec[104:136] = RENT_SYSVAR
    rec[136:168] = CLOCK_SYSVAR
    rec[168:200] = b58d(bh["blockhash"])
    struct.pack_into("<Q", rec, 200, VOTE_RENT_LAMPORTS)
    struct.pack_into("<Q", rec, 208, COMMISSION)
    out = run_binary(bytes(rec))
    tx = bytes.fromhex(out["tx"])
    if not armed(live_flag):
        log("init: DRY-RUN — create+init tx built (%d bytes), payer "
            "signature %s; not submitted (arm with --live and "
            "LEAN_VOTE_LIVE=1)" % (len(tx), b58e(tx[1:65])))
        return 0
    # The Lean init path makes the identity the authorized withdrawer
    # (PHASE5-SLICE2.md). That is unsafe on mainnet: the withdrawer must be
    # a cold key that never touches the server. Use `solana
    # create-vote-account` with a cold withdrawer instead (runbook step 3).
    if os.environ.get("LEAN_ALLOW_HOT_WITHDRAWER") != "1":
        raise FailClosed("init --live would make the hot identity the "
                         "authorized withdrawer; use the runbook's "
                         "create-vote-account with a cold withdrawer")
    preflight_send(VOTE_RENT_LAMPORTS + 2 * FEE_PER_SIGNATURE, "init")
    sig = send_and_confirm(tx)
    record_spend(VOTE_RENT_LAMPORTS + 2 * FEE_PER_SIGNATURE)
    data, info = account_data(VOTE_PK)
    vs = parse_vote_state(data)
    if info["owner"] != "Vote111111111111111111111111111111111111111" \
            or vs["node"] != b58d(IDENTITY_PK):
        raise FailClosed("init: post-create verification failed")
    save_json("tower.json", fresh_tower())
    log("init: vote account created + initialized, tx %s; on-chain "
        "state verified (node = identity, commission %d)"
        % (sig, COMMISSION))
    return 0


def reconcile(onchain):
    """Local tower mirror vs on-chain state. Returns the tower to use."""
    local = load_json("tower.json", None)
    chain = {"root_flag": onchain["root_flag"], "root": onchain["root"],
             "last_voted": onchain["lockouts"][-1][0]
             if onchain["lockouts"] else 0,
             "lockouts": onchain["lockouts"]}
    if local is None:
        save_json("tower.json", chain)
        log("reconcile: adopted on-chain tower as the local mirror "
            "(lockouts=%d, root=%d)" % (len(chain["lockouts"]),
                                        chain["root"]))
        return chain
    if local != chain:
        raise FailClosed(
            "tower mismatch: local %s vs on-chain %s — refusing to vote"
            % (local, chain))
    return local


def cmd_run(live_flag):
    data, info = account_data(VOTE_PK)
    if data is None:
        log("run: vote account not created yet (run `init` after "
            "funding); skipping")
        return 0
    if info["owner"] != "Vote111111111111111111111111111111111111111":
        raise FailClosed("vote account owner is not the vote program")
    onchain = parse_vote_state(data)
    if onchain["node"] != b58d(IDENTITY_PK):
        raise FailClosed("vote account node pubkey is not the identity")
    tower = reconcile(onchain)

    bal = rpc("getBalance", [IDENTITY_PK])
    bal = bal["value"] if isinstance(bal, dict) else bal
    if bal < MIN_IDENTITY_BALANCE:
        log("run: identity balance %d below the %.3f SOL runway floor; "
            "skipping" % (bal, MIN_IDENTITY_BALANCE / 1e9))
        return 0

    slot = rpc("getSlot", [])   # finalized
    sh_data, _ = account_data(SLOTHASHES_SYSVAR)
    entries = parse_slothashes(sh_data, slot)
    # Vote for the newest ROOTED sysvar slot: near-tip sysvar entries
    # sit on unrooted forks whose hashes getBlock may legitimately
    # disagree with, while a rooted slot has exactly one hash and is
    # an ancestor of every live fork. The vote program checks the
    # update hash against this sysvar, so the sysvar is authoritative.
    cand = None
    cand_hash = None
    for s, h in entries:
        if s <= slot and s > tower["last_voted"] and s > tower["root"]:
            cand, cand_hash = s, h
            break
    if cand is None:
        log("run: no new slot to vote for (last voted %d, root %d, "
            "cluster %d); skipping" % (tower["last_voted"], tower["root"],
                                       slot))
        return 0

    forks = load_json("forks.json", {})
    # ancestry is only ever needed for existing lockouts (the candidate
    # itself is trivially its own ancestor); an empty tower needs none
    floor = min([x[0] for x in tower["lockouts"]]) if tower["lockouts"] \
        else cand
    if not ensure_chain(forks, cand, floor):
        raise FailClosed("could not complete the candidate fork chain "
                         "down to slot %d" % floor)
    save_json("forks.json", forks)
    # NOTE: the update hash is the candidate's BANK hash, taken from
    # the SlotHashes sysvar — that is what the vote program checks.
    # It is NOT the getBlock "blockhash" (a PoH entry hash); the two
    # differ by construction, so no cross-check applies. getBlock is
    # used only for parent links above.

    bh = rpc("getLatestBlockhash", [])["value"]
    height = rpc("getBlockHeight", [])
    if height > bh["lastValidBlockHeight"]:
        raise FailClosed("latest blockhash already expired")

    post = json.loads(json.dumps(tower))
    record_py(post, cand)
    fs8, fs4, total, other = stake_inputs(forks, post, cand,
                                          tower["last_voted"])

    seed = load_wallet("lean-validator", IDENTITY_PK)
    rec = bytearray(752)
    struct.pack_into("<Q", rec, 0, 1)
    rec[8:40] = seed
    rec[40:72] = b58d(VOTE_PK)
    rec[72:104] = VOTE_PROGRAM
    rec[104:136] = b58d(bh["blockhash"])
    struct.pack_into("<Q", rec, 152, cand)
    rec[160:192] = cand_hash
    struct.pack_into("<Q", rec, 192, fs8 // STAKE_SCALE)
    struct.pack_into("<Q", rec, 200, fs4 // STAKE_SCALE)
    struct.pack_into("<Q", rec, 208, total // STAKE_SCALE)
    struct.pack_into("<Q", rec, 216, other // STAKE_SCALE)
    rec[224:752] = tower_block_bytes(tower)
    hash_by_slot = {s_: h for s_, h in entries}
    chain = chain_records(forks, cand, floor, hash_by_slot) \
        if tower["lockouts"] else []
    frec = bytearray()
    frec += struct.pack("<Q", len(chain))
    for s_, parent, h in chain:
        frec += struct.pack("<QQ", s_, parent) + h
    out = run_binary(bytes(rec) + bytes(frec))
    if out["decision"] != "1":
        log("run: Tower decision = skip for slot %d (lockout, "
            "threshold, or switch rule); nothing submitted" % cand)
        return 0
    tx = bytes.fromhex(out["tx"])
    if not armed(live_flag):
        log("run: DRY-RUN — vote for slot %d built (%d bytes, "
            "switch=%s), signature %s; not submitted"
            % (cand, len(tx), out.get("switch"), b58e(tx[1:65])))
        return 0
    preflight_send(FEE_PER_SIGNATURE, "vote for slot %d" % cand)
    # Persist the advanced tower BEFORE sending: if the process dies after
    # the send, a restart must not vote against the lockouts just signed.
    save_json("tower.json", tower_from_block(bytes.fromhex(out["tower"])))
    record_spend(FEE_PER_SIGNATURE)
    sig = send_and_confirm(tx)
    log("run: vote for slot %d LANDED, tx %s (switch=%s)"
        % (cand, sig, out.get("switch")))
    return 0


def main():
    args = sys.argv[1:]
    live_flag = "--live" in args
    args = [a for a in args if a != "--live"]
    if not args:
        print(__doc__)
        return 2
    cmd = args[0]
    try:
        if cmd in ("init", "run") and live_flag:
            single_instance_lock()
        if cmd == "status":
            return cmd_status()
        if cmd == "init":
            return cmd_init(live_flag)
        if cmd == "run":
            loops = 1
            sleep_s = 20
            if "--loop" in args:
                loops = int(args[args.index("--loop") + 1])
            if "--sleep" in args:
                sleep_s = int(args[args.index("--sleep") + 1])
            for i in range(loops):
                rc = cmd_run(live_flag)
                if rc != 0:
                    return rc
                if i + 1 < loops:
                    time.sleep(sleep_s)
            return 0
        print("unknown command: %s" % cmd)
        return 2
    except FailClosed as e:
        log("FAIL-CLOSED: %s" % e)
        return 2


if __name__ == "__main__":
    sys.exit(main())
