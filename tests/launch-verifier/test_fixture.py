import hashlib, json, os, subprocess, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
def call(*args):
    return subprocess.run(args,cwd=here,text=True,capture_output=True,check=False)
norm=call("python3","capture.py","solana.json","publicnode.json")
assert norm.returncode == 0, norm.stderr
w=json.loads(norm.stdout)
assert w == json.loads((here/"witness.json").read_text())
assert w["slot"] == 480069544 and w["instructionIndex"] == 8
assert w["mint"] == "6pkKDRS4qCpjoiJS2FcZuaRATCZmrEWibSDKjNPbL5yB"
assert w["leanVanity"] is False
cases = [
    ("positive",{},0),
    ("wrong mint",{"mint":w["creator"]},1),
    ("missing creator signature",{"signerKeys":[x for x in w["signerKeys"] if x != w["creator"]]},1),
    ("wrong custody",{"custodyOwner":w["creator"]},1),
    ("wrong token program",{"tokenProgram":w["system"]},1),
    ("wrong Global",{"globalAccount":w["mint"]},1),
    ("aliased accounts",{"mint":w["custody"],"custodyMint":w["custody"]},1),
]
audit = "'LaunchWitness.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]"
results={}
for name, patch, code in cases:
    with tempfile.NamedTemporaryFile(mode="w",suffix=".json") as f:
        json.dump(w|patch,f);f.flush()
        p=call(os.getenv("LEAN","lean"),"--run","LaunchWitness.lean",f.name)
    assert p.returncode == code and audit in p.stdout, (name,p.returncode,p.stdout,p.stderr)
    results[name]="accepted" if code == 0 else "rejected"
receipt = {k:w[k] for k in ("signature","slot","instructionIndex","mint","transactionSha256","leanVanity")}
receipt.update(schema="clawd.curve-v2.launch-fixture.v1", tokenProgram=w["tokenProgram"],
    theorem="LaunchWitness.check_sound", checkerSha256=hashlib.sha256((here/"LaunchWitness.lean").read_bytes()).hexdigest(),
    normalizedWitnessSha256=hashlib.sha256((here/"witness.json").read_bytes()).hexdigest(),
    cases=results, scope="normalized witness rules; RPC finality/execution and Python decoding/PDA derivation are trusted inputs")
print(json.dumps(receipt, indent=2))
