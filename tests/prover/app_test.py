import hashlib, hmac, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "app"))
import clawd_app as a

sec, body = "s3cret", b'{"x":1}'
good = "sha256=" + hmac.new(sec.encode(), body, hashlib.sha256).hexdigest()
assert a.valid_signature(sec, body, good)
assert not a.valid_signature(sec, body, "sha256=00") and not a.valid_signature(sec, body, None) and not a.valid_signature("", body, good)

SHA = "a" * 40
cfg = {"installation_id": 7, "repos": {"o/r": ["proofs/A.lean"]}, "toolchain": "t"}
def pl(**kw):
    p = {"action": "synchronize", "installation": {"id": 7}, "repository": {"full_name": "o/r"},
         "pull_request": {"head": {"sha": SHA, "repo": {"full_name": "o/r"}}}}
    p.update(kw); return p
class GH:
    def __init__(s, data=b"theorem t : True := trivial"): s.data, s.checks, s.shas = data, [], []
    def get_file(s, r, p, sha): s.shas.append(sha); return s.data
    def create_check(s, *x): s.checks.append(x)
def run(payload, gh=None, prover=lambda s: True, ev="pull_request", d="d1", dd=None):
    gh = gh or GH(); return a.handle(ev, payload, d, cfg, gh, prover, dd or a.Dedupe()), gh

r, g = run(pl()); assert r == "success" and g.checks[0][1] == SHA and g.shas == [SHA]
assert run(pl(), prover=lambda s: False)[0] == "failure"
def boom(s): raise TimeoutError()
assert run(pl(), prover=boom)[0] == "failure"            # timeout never passes
assert run(pl(), gh=GH(None))[0] == "failure"            # missing file never passes
assert run(pl(), gh=GH(b"x" * (a.MAX_BYTES + 1)))[0] == "failure"
assert run(pl(installation={"id": 8}))[0] == "rejected: installation"
assert run(pl(repository={"full_name": "evil/r"}))[0] == "rejected: repository"
assert run(pl(action="closed"))[0] == "ignored: action"
assert run(pl(), ev="push")[0] == "ignored: event"
fork = pl(); fork["pull_request"]["head"]["repo"]["full_name"] = "f/r"
r, g = run(fork); assert r == "skipped: fork" and not g.checks
bad = pl(); bad["pull_request"]["head"]["sha"] = "main"
assert run(bad)[0] == "rejected: sha"
dd = a.Dedupe(); run(pl(), dd=dd); assert run(pl(), dd=dd)[0] == "skipped: replay"
assert a.check_conclusion([]) == "failure"
print("app tests passed")
