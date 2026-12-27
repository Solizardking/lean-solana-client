"""Build and smoke-test the bounded offline native Crust research client."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from host_feasibility import COMPILER_PIN, IR_PIN, EMITTER_PIN, LLVM, digest

HERE = Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--crust-root",required=True,type=Path)
    p.add_argument("--llvm-emitter",required=True,type=Path)
    p.add_argument("--out",required=True,type=Path)
    a=p.parse_args()
    root=a.crust_root.resolve()
    sys.path.insert(0,str(root))
    from compiler.version import compiler_sha256
    from compiler.parser import parse_source
    from compiler.typecheck import check_module
    from compiler.ir import lower_module
    from compiler.codegen_lean import generate_checked_module
    src=(HERE/"batch_summary.crust").read_text()
    ast=parse_source(src)
    ir=lower_module(ast,check_module(ast))
    if compiler_sha256()!=COMPILER_PIN or digest(json.dumps(ir,sort_keys=True,separators=(",",":")).encode())!=IR_PIN:
        raise SystemExit("compiler or source IR not pinned")
    if generate_checked_module(ast,"CrustClientGenerated")!=(HERE/"GeneratedBatchSummary.lean").read_text():
        raise SystemExit("generated Lean source differs; regenerate before building")
    emitter=a.llvm_emitter.resolve()
    if digest(emitter.read_bytes())!=EMITTER_PIN:
        raise SystemExit("emitter pin mismatch")
    spec=importlib.util.spec_from_file_location("emitter",emitter)
    e=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(e)
    with tempfile.TemporaryDirectory() as tmp:
        obj=Path(tmp)/"crust.o"
        e.compile_object(LLVM.encode(),obj,"O3")
        a.out.parent.mkdir(parents=True,exist_ok=True)
        subprocess.run(["gcc","-std=c11","-O2","-Wall","-Wextra","-Werror","-static",str(HERE/"client.c"),str(obj),"-o",str(a.out)],check=True)
    print(json.dumps({"scope":"offline fictional counts; C CLI, Crust arithmetic fixed LLVM template, Lean source generation only","elf_bytes":a.out.stat().st_size,"elf_sha256":digest(a.out.read_bytes()),"generated_lean_sha256":digest((HERE/"GeneratedBatchSummary.lean").read_bytes())},sort_keys=True))
if __name__=="__main__":
    main()
