#!/usr/bin/env python3
"""Generate tests/solana/tower_expected.lean: expected Tower states and
decision codes for the Lean Tower tests (prog/solana/tower.lean).

The reference Tower below is an independent implementation of the rules
in PHASE5-VOTING.md (Agave `process_next_vote_slot` / `pop_expired_votes`
/ `double_lockouts`, `Tower::is_locked_out`, threshold and switch rules),
written against the raw 528-byte tower block layout so the Lean test can
compare the whole block byte for byte:

  block: rootFlag u64, root u64, n u64, lastVoted u64,
         then 31 records of (slot u64, confirmation_count u64).

The block model mirrors the Lean writes exactly (popExpired only changes
n; shiftFront leaves the vacated last cell stale; pushRec writes one
cell), which is what makes a full-block comparison meaningful.
"""
import struct

MAXL = 31


class Block:
    def __init__(self, root_flag, root, locks, last):
        self.root_flag = root_flag
        self.root = root
        self.cells = list(locks) + [(0, 0)] * (MAXL - len(locks))
        self.n = len(locks)
        self.last = last

    def record(self, slot):
        if slot <= self.last:
            return 0
        # pop_expired_votes: newest not locked out at `slot` -> pop
        while self.n > 0:
            s, cc = self.cells[self.n - 1]
            if s + (1 << cc) < slot:
                self.n -= 1
            else:
                break
        code = 1
        if self.n == MAXL:
            self.root_flag = 1
            self.root = self.cells[0][0]
            for i in range(MAXL - 1):
                self.cells[i] = self.cells[i + 1]
            self.n = MAXL - 1
            code = 2
        self.cells[self.n] = (slot, 1)
        self.n += 1
        self.last = slot
        for i in range(self.n):
            s, cc = self.cells[i]
            if self.n > i + cc:
                self.cells[i] = (s, cc + 1)
        return code

    def bytes(self):
        out = struct.pack("<QQQQ", self.root_flag, self.root, self.n,
                          self.last)
        for s, cc in self.cells:
            out += struct.pack("<QQ", s, cc)
        assert len(out) == 528
        return out


def ancestors(forks, slot):
    """fork walk: forks maps slot -> parent"""
    out = set()
    cur = slot
    while cur in forks:
        cur = forks[cur]
        out.add(cur)
    return out


def can_vote(tower, forks, cand):
    sim = Block(tower.root_flag, tower.root, tower.cells[:tower.n],
                tower.last)
    if sim.record(cand) == 0:
        return 0
    anc = ancestors(forks, cand)
    for i in range(sim.n):
        s = sim.cells[i][0]
        if s != cand and s not in anc:
            return 0
    return 1


# ------------------------------------------------------------------ forks --
# chain: 98<-99<-100<-101<-102<-103 ; side fork: 101<-105<-106
FORKS = {99: 98, 100: 99, 101: 100, 102: 101, 103: 102, 105: 101, 106: 105}
FORK_RECORDS = [(s, FORKS[s]) for s in sorted(FORKS)]

# -------------------------------------------------------------- scenarios --
SCEN = {}

# A: expiry boundary. Tower [(100,1)], root Some(0), last 100.
# record(102): 100+2^1 = 102 >= 102 -> still locked, no pop.
a = Block(1, 0, [(100, 1)], 100)
code_a1 = a.record(102)
SCEN["A1"] = (Block(1, 0, [(100, 1)], 100), a, code_a1)
# record(103) from the same start: 102 < 103 -> popped.
a = Block(1, 0, [(100, 1)], 100)
code_a2 = a.record(103)
SCEN["A2"] = (Block(1, 0, [(100, 1)], 100), a, code_a2)

# B: doubling chain, votes 100..107 from an empty tower.
b = Block(1, 0, [], 0)
codes_b = [b.record(s) for s in range(100, 108)]
SCEN["B"] = (Block(1, 0, [], 0), b, codes_b[-1])

# C: root advancement, votes 200..231 (32 votes) from an empty tower.
c = Block(1, 0, [], 0)
codes_c = [c.record(s) for s in range(200, 232)]
SCEN["C"] = (Block(1, 0, [], 0), c, codes_c[-1])
assert codes_c[-1] == 2 and c.root == 200 and c.n == 31

# D: ignore a slot <= last voted (state = B's final tower, record 105).
d = Block(b.root_flag, b.root, b.cells[:b.n], b.last)
code_d = d.record(105)
assert code_d == 0
SCEN["D"] = (b, d, code_d)

# E: canVote on the fork table. Tower [(102,2)], last 102.
e = Block(1, 0, [(102, 2)], 102)
E_CODES = {
    "E1": can_vote(e, FORKS, 103),   # descendant of 102 -> legal
    "E2": can_vote(e, FORKS, 106),   # side fork, 102 not an ancestor -> no
    "E3": can_vote(e, FORKS, 102),   # not > last voted -> no
}
assert E_CODES == {"E1": 1, "E2": 0, "E3": 0}, E_CODES
SCEN["E"] = (e, e, 0)

# F: threshold checks on a synthetic 9-deep tower.
F_LOCKS = [(300, 9), (301, 8), (302, 7), (303, 6), (304, 5), (305, 4),
           (306, 3), (307, 2), (308, 1)]
f_post = Block(1, 0, F_LOCKS, 308)
f_pre_same = Block(1, 0, F_LOCKS, 308)                 # contains (300, 9)
f_pre_diff = Block(1, 0, [(300, 8)] + F_LOCKS[1:], 308)  # (300, 8) instead
F_SHALLOW = Block(1, 0, F_LOCKS[:5], 304)
SCEN["F"] = (f_post, f_post, 0)

# G: switch decisions on E's tower / fork table.
# cand 103 descends from last (102) -> 1 regardless of stake.
# cand 106 does not: switch iff other-fork stake < 38% of total.
G_CODES = {"G1": 1, "G2": 1 if 30 * 50 < 100 * 19 else 0,
           "G3": 1 if 45 * 50 < 100 * 19 else 0}
assert G_CODES == {"G1": 1, "G2": 1, "G3": 0}, G_CODES

# ------------------------------------------------------------- emit Lean --
out = []
out.append("-- GENERATED by scripts/gen_tower_expected.py -- do not edit "
           "by hand.")
out.append("namespace TWE")


def emit_block(name, blk):
    data = blk.bytes()
    out.append("")
    out.append(f"-- {name}: tower block, n={blk.n}, root={blk.root}, "
               f"last={blk.last}")
    out.append(f"def put_{name} (dst w : UInt64) : UInt64 :=")
    stmts = []
    for i in range(0, 528, 8):
        v = struct.unpack("<Q", data[i:i + 8])[0]
        stmts.append(f"store64 (dst + {i}) 0x{v:016x}")
    body = " w\n  let w := ".join(stmts)
    out.append(f"  let w := {body} w")
    out.append("  w")


def emit_forks():
    out.append("")
    out.append(f"-- fork table: {len(FORK_RECORDS)} records "
               "(slot, parent); hashes are filler (unused by the checks)")
    out.append("def put_forks (dst w : UInt64) : UInt64 :=")
    stmts = [f"store64 dst {len(FORK_RECORDS)}"]
    for i, (s, p) in enumerate(FORK_RECORDS):
        base = 8 + 48 * i
        stmts.append(f"store64 (dst + {base}) {s}")
        stmts.append(f"store64 (dst + {base + 8}) {p}")
    body = " w\n  let w := ".join(stmts)
    out.append(f"  let w := {body} w")
    out.append("  w")


for name, (init, final, code) in SCEN.items():
    emit_block(f"init{name}", init)
    emit_block(f"exp{name}", final)
    out.append(f"def code_{name} : UInt64 := {code}")
emit_block("initFpreDiff", f_pre_diff)
emit_block("initFshallow", F_SHALLOW)
emit_forks()
for k, v in E_CODES.items():
    out.append(f"def code_{k} : UInt64 := {v}")
for k, v in G_CODES.items():
    out.append(f"def code_{k} : UInt64 := {v}")
out.append("")
out.append("end TWE")
print("\n".join(out))
