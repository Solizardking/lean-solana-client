"""Run deterministic local CLI conformance; no network or wallet."""
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys

exe=Path(sys.argv[1]).resolve()
values=[0,1,2,31,32,63,64,159,160,161,191,192,193,(1<<64)-2,(1<<64)-1]
rows=[]
def run(args,expected):
    p=subprocess.run([str(exe),*map(str,args)],capture_output=True,text=True)
    assert p.returncode==0 and not p.stderr and json.loads(p.stdout)==expected
    rows.append([args,expected])
for a,b in itertools.product(values,repeat=2):
    run(["summary",a,b],{"expected":a,"observed":b,"remaining":max(0,a-b),"complete":a==b})
for t,l,r in itertools.product(values,repeat=3):
    run(["counts",t,l,r],{"total":t,"left":l,"right":r,"agrees":l+r==t})
bad=[[],["summary"],["summary","-1","2"],["summary","18446744073709551616","0"],["summary","x","0"],["counts","1","2"],["other","1","2"]]
for args in bad:
    p=subprocess.run([str(exe),*args],capture_output=True,text=True)
    assert p.returncode==2 and not p.stdout
print(json.dumps({"schema":"lean-crust-client/native-cli/v1","scope":"static host executable over fictional count arguments, no ledger, network, signatures or consensus","valid_cases":len(rows),"invalid_cli_inputs":len(bad),"mismatches":0,"fixture_sha256":hashlib.sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest(),"elf_bytes":exe.stat().st_size,"elf_sha256":hashlib.sha256(exe.read_bytes()).hexdigest()},sort_keys=True,indent=2))
