"""Exact-IR-gated native host experiment for three fictional count functions."""
import argparse
import ctypes
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
COMPILER_PIN = "b1eef74c507092b239e5efc691868be360a9d2f5381a7f3ec807530655e41583"
IR_PIN = "bf42e0c2be24331e125da73812e81cbd32ce006f1d80d02126c13bbf643d4d91"
EMITTER_PIN = "5ae7fced78642e6514bc5d73041728e6ae4c396f97b49a76e4df2012445ae28f"
MAX = (1 << 64) - 1
# Intentionally fixed manual lowering, gated on the complete typed IR.
LLVM = '''
source_filename = "batch_summary.crust"
define i64 @remaining_records(i64 %expected, i64 %observed) {
  %ok = icmp ule i64 %observed, %expected
  %diff = sub i64 %expected, %observed
  %result = select i1 %ok, i64 %diff, i64 0
  ret i64 %result
}
define i64 @batch_complete(i64 %expected, i64 %observed) {
  %ok = icmp eq i64 %expected, %observed
  %result = zext i1 %ok to i64
  ret i64 %result
}
define i64 @count_agrees(i64 %total, i64 %left, i64 %right) {
  %ok = icmp ule i64 %left, %total
  %diff = sub i64 %total, %left
  %eq = icmp eq i64 %right, %diff
  %both = and i1 %ok, %eq
  %result = zext i1 %both to i64
  ret i64 %result
}
'''
def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--crust-root", type=Path, required=True)
    p.add_argument("--llvm-emitter", type=Path, required=True)
    a = p.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise SystemExit("only Linux x86-64 tested")
    root = a.crust_root.resolve()
    sys.path.insert(0, str(root))
    from compiler.version import compiler_sha256
    from compiler.parser import parse_source
    from compiler.typecheck import check_module
    from compiler.ir import lower_module
    from compiler.interp import load_module, call
    if compiler_sha256() != COMPILER_PIN:
        raise SystemExit("compiler pin mismatch")
    emitter = a.llvm_emitter.resolve()
    if digest(emitter.read_bytes()) != EMITTER_PIN:
        raise SystemExit("LLVM emitter pin mismatch")
    src = (HERE / "batch_summary.crust").read_text()
    parsed = parse_source(src)
    lowered = lower_module(parsed, check_module(parsed))
    if digest(json.dumps(lowered, sort_keys=True, separators=(",", ":")).encode()) != IR_PIN:
        raise SystemExit("unsupported typed IR; no host artifact emitted")
    spec = importlib.util.spec_from_file_location("pinned_emitter", emitter)
    e = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(e)
    module = load_module(src)
    vals = [0, 1, 2, 31, 32, 63, 64, 159, 160, 161, 191, 192, 193, MAX-1, MAX]
    result = {}
    with tempfile.TemporaryDirectory() as tmp:
        w = Path(tmp)
        for opt in ("O0", "O3"):
            obj, alternate = w / "one.o", w / "two.o"
            e.compile_object(LLVM.encode(), obj, opt)
            e.compile_object(LLVM.encode(), alternate, opt)
            assert obj.read_bytes() == alternate.read_bytes()
            lib = w / (opt + ".so")
            subprocess.run(["gcc", "-shared", str(obj), "-o", str(lib)], check=True)
            native = ctypes.CDLL(str(lib))
            n = 0
            def check(name, args, expect):
                nonlocal n
                f = getattr(native, name)
                f.argtypes = [ctypes.c_uint64] * len(args)
                f.restype = ctypes.c_uint64
                assert f(*args) == expect == call(module, name, *args)
                n += 1
            for x,y in itertools.product(vals, repeat=2):
                check("remaining_records", (x,y), max(0,x-y))
                check("batch_complete", (x,y), x==y)
            for t,l,r in itertools.product(vals, repeat=3):
                check("count_agrees", (t,l,r), l+r==t)
            result[opt] = {"cases":n,"object_bytes":obj.stat().st_size,"object_sha256":digest(obj.read_bytes()),"repeat_equal":True,"mismatches":0}
    print(json.dumps({"schema":"lean-crust-client/host-feasibility/v1","scope":"manual LLVM lowering of exactly the pinned typed IR, synthetic counts only; not a native general compiler, Lean equivalence, client runtime or validator","typed_ir_sha256":IR_PIN,"compiler_sha256":COMPILER_PIN,"emitter_sha256":EMITTER_PIN,"llvm_ir_sha256":digest(LLVM.encode()),"target":"x86_64-pc-linux-gnu","results":result,"python":platform.python_version(),"gcc":subprocess.check_output(["gcc","--version"],text=True).splitlines()[0]},indent=2,sort_keys=True))
if __name__ == "__main__":
    main()
