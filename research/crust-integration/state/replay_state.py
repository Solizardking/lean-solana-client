"""Fictional local record journal replay, reference parity, snapshot restore."""
import hashlib
import importlib.util
import itertools
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = "b1eef74c507092b239e5efc691868be360a9d2f5381a7f3ec807530655e41583"

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    root = Path(sys.argv[1]).resolve()
    sys.path.insert(0, str(root))
    from compiler.version import compiler_sha256
    from compiler.interp import load_module, call
    if compiler_sha256() != PIN:
        raise SystemExit("compiler pin mismatch")
    source = HERE / "state.crust"
    module = load_module(source.read_text())
    cases = []
    ops = tuple(itertools.product(("append", "remove"), (0, 1, 2, 5)))
    with tempfile.TemporaryDirectory() as work:
        w = Path(work)
        generated = w / "generated.py"
        subprocess.run([sys.executable, str(root/"crust"), "compile", str(source), "--target","python","--out",str(generated)],check=True,stdout=subprocess.DEVNULL,cwd=root)
        spec=importlib.util.spec_from_file_location("generated",generated)
        fn=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(fn)
        checks=0
        for capacity in (0,1,3,7):
            for actions in itertools.product(ops, repeat=3):
                count=0
                expected=0
                history=[]
                for i,(op,amount) in enumerate(actions):
                    if op=="append":
                        expected=min(expected+amount,capacity) if expected+amount<=capacity else expected
                        candidates=(fn.append_count(count,amount,capacity),call(module,"append_count",count,amount,capacity))
                    else:
                        expected=expected-amount if amount<=expected else expected
                        candidates=(fn.remove_count(count,amount),call(module,"remove_count",count,amount))
                    assert candidates==(expected,expected)
                    count=candidates[0]
                    assert 0<=count<=capacity
                    assert fn.remaining_capacity(count,capacity)==capacity-count==call(module,"remaining_capacity",count,capacity)
                    checks+=4
                    history.append(count)
                    # Snapshots are ordinary synthetic local values, not Solana accounts.
                    data=canonical({"capacity":capacity,"count":count,"step":i+1})
                    snapshot=w/"snapshot.json"
                    snapshot.write_bytes(data)
                    restored=json.loads(snapshot.read_bytes())
                    assert restored=={"capacity":capacity,"count":count,"step":i+1}
                    count=restored["count"]
                cases.append([capacity,actions,history])
        print(json.dumps({"schema":"crust-client/fictional-state-journal/v1","scope":"synthetic bounded record journal, interpreter and generated Python; no Solana account database, network, execution, funds or consensus","sequences":len(cases),"steps":len(cases)*3,"comparisons":checks,"snapshot_roundtrips":len(cases)*3,"mismatches":0,"fixture_sha256":digest(canonical(cases)),"source_sha256":digest(source.read_bytes()),"generated_python_sha256":digest(generated.read_bytes()),"compiler_sha256":PIN},indent=2,sort_keys=True))
if __name__=="__main__":
    main()
