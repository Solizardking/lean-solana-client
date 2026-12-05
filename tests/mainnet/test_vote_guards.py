#!/usr/bin/env python3
"""Offline tests for the vote_loop.py mainnet guards (no network, no keys).
Run: python3 tests/mainnet/test_vote_guards.py"""
import importlib.util, os, sys, tempfile

d = tempfile.mkdtemp()
os.environ["LEAN_VOTE_STATE_DIR"] = d
os.environ.pop("LEAN_VOTE_KILL", None)
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location(
    "vl", os.path.join(here, "..", "..", "scripts", "vote_loop.py"))
vl = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vl)
vl.STATE_DIR = d
vl.KILL_FILE = os.path.join(d, "KILL")

state = {"genesis": vl.MAINNET_GENESIS, "cert": None, "bal": 2_000_000_000}


def fake_rpc(m, p):
    return {"getGenesisHash": state["genesis"],
            "getAgGenesisCert": state["cert"],
            "getBalance": {"value": state["bal"]}}[m]


vl.rpc = fake_rpc
fails = 0


def expect(ok, name, fn):
    global fails
    try:
        fn()
        got = True
    except vl.FailClosed as e:
        got = False
        msg = str(e)
    if got == ok:
        print("PASS", name)
    else:
        fails += 1
        print("FAIL", name, "" if got else msg)


expect(True, "tower-cluster-ok", lambda: vl.preflight_send(5000, "t"))
state["cert"] = {"block": {"slot": 459652999}}
expect(False, "alpenglow-refuses", lambda: vl.preflight_send(5000, "t"))
state["cert"] = None
state["genesis"] = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
expect(False, "wrong-genesis-refuses", lambda: vl.preflight_send(5000, "t"))
state["genesis"] = vl.MAINNET_GENESIS
open(vl.KILL_FILE, "w").close()
expect(False, "kill-file-refuses", lambda: vl.preflight_send(5000, "t"))
os.remove(vl.KILL_FILE)
os.environ["LEAN_VOTE_KILL"] = "1"
expect(False, "kill-env-refuses", lambda: vl.preflight_send(5000, "t"))
del os.environ["LEAN_VOTE_KILL"]
expect(False, "spend-cap-refuses",
       lambda: vl.preflight_send(vl.SPEND_CAP_LAMPORTS + 1, "t"))
state["bal"] = vl.MIN_IDENTITY_BALANCE + 4999
expect(False, "floor-refuses", lambda: vl.preflight_send(5000, "t"))
state["bal"] = 2_000_000_000
vl.record_spend(vl.SPEND_CAP_LAMPORTS - 1000)
expect(False, "cumulative-cap-refuses", lambda: vl.preflight_send(5000, "t"))
vl.save_json("spend.json", {"lamports": 0, "sends": [9e18] * 0})
import time
vl.save_json("spend.json", {"lamports": 0,
                            "sends": [time.time()] * vl.MAX_SENDS_PER_HOUR})
expect(False, "rate-limit-refuses", lambda: vl.preflight_send(5000, "t"))
vl.single_instance_lock()
import subprocess
r = subprocess.run([sys.executable, "-c",
    "import fcntl,os;fd=os.open(%r,os.O_RDWR);fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)"
    % os.path.join(d, "vote-loop.lock")], capture_output=True)
print("PASS second-instance-locked-out" if r.returncode != 0
      else "FAIL second-instance-locked-out")
fails += r.returncode == 0
print("guards: %s" % ("ALL PASS" if not fails else "%d FAIL" % fails))
sys.exit(1 if fails else 0)
