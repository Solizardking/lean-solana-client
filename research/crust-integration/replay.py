"""Offline Crust batch bookkeeping: compile a .crust module and compare two backends."""
import argparse
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "b1eef74c507092b239e5efc691868be360a9d2f5381a7f3ec807530655e41583"
MAX = (1 << 64) - 1

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--crust-root", type=Path, required=True)
    args = parser.parse_args()
    root = args.crust_root.resolve()
    sys.path.insert(0, str(root))
    from compiler.version import compiler_sha256
    from compiler.interp import load_module, call
    if compiler_sha256() != PIN:
        raise SystemExit("Crust compiler source pin differs; review and repin before replay")
    source = HERE / "batch_summary.crust"
    module = load_module(source.read_text())
    values = [0, 1, 2, 31, 32, 63, 64, 159, 160, 161, 191, 192, 193, MAX-1, MAX]
    rows = []
    with tempfile.TemporaryDirectory() as work:
        generated = Path(work) / "generated.py"
        command = [sys.executable, str(root / "crust"), "compile", str(source), "--target", "python", "--out", str(generated)]
        subprocess.run(command, cwd=root, check=True, stdout=subprocess.DEVNULL)
        first = generated.read_bytes()
        subprocess.run(command, cwd=root, check=True, stdout=subprocess.DEVNULL)
        if first != generated.read_bytes():
            raise SystemExit("non-deterministic generated code")
        spec = importlib.util.spec_from_file_location("crust_generated", generated)
        compiled = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(compiled)
        def check(name, args, expected):
            interpreted = call(module, name, *args)
            emitted = getattr(compiled, name)(*args)
            if interpreted != expected or emitted != expected:
                raise AssertionError((name, args, expected, interpreted, emitted))
            rows.append([name, list(args), expected])
        for a,b in itertools.product(values, repeat=2):
            check("remaining_records", (a,b), max(0,a-b))
            check("batch_complete", (a,b), a==b)
        for total,left,right in itertools.product(values, repeat=3):
            check("count_agrees", (total,left,right), left+right==total)
    print(json.dumps({"schema":"lean-crust-client/fictional-counts/v1","source_sha256":digest(source.read_bytes()),"compiler_sha256":PIN,"generated_python_sha256":digest(first),"cases":len(rows),"comparisons":2*len(rows),"mismatches":0,"fixture_sha256":digest(json.dumps(rows,separators=(",",":")).encode()),"deterministic_generated_bytes":True,"scope":"fictional unsigned record counts only; interpreter and Python emission; no Lean kernel, native host ELF, network, ledger replay, signing, or consensus"},indent=2,sort_keys=True))

if __name__ == "__main__":
    main()
