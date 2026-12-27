"""Compile the project from source in a temporary directory. Invoke via lake env."""
import os
import re
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
from graphlib import TopologicalSorter

from check_examples import main as examples

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def main():
    examples()
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    paths = [Path(p).resolve() for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
    # Eliminate any earlier BLP builds from Lean's search path.
    paths = [p for p in paths if not any((p/q).exists() for q in ("BLP","BLP.olean","Double.olean"))]
    require(any((p/"Mathlib").is_dir() for p in paths), "Run lake exe cache get, then lake env python3 verify.py")
    files = [ROOT/"BLP.lean",ROOT/"Double.lean",*sorted((ROOT/"BLP").glob("*.lean"))]
    modules = {".".join(f.relative_to(ROOT).with_suffix("").parts):f for f in files}
    deps = {name:set(re.findall(r"^import (BLP[.\w]*)",f.read_text(encoding="utf-8"),re.M))
            for name,f in modules.items()}
    require(len(modules)==61 and deps["BLP"] == set(modules)-{"BLP","Double"}, "unexpected module list")
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        cache = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join(map(str,[cache,*paths]))
        def run(*args):
            result = subprocess.run(args,cwd=cache,env=env,text=True,stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT,encoding="utf-8")
            require(result.returncode==0, f"{args} failed\n{result.stdout[-3200:]}")
            return result.stdout
        version=run("lean","--version")
        print(version.strip(),flush=True)
        require("version 4.37.0," in version,"unexpected Lean version")
        (cache/"BLP").mkdir()
        for i,name in enumerate(TopologicalSorter(deps).static_order(),1):
            f=modules[name]
            rel=f.relative_to(ROOT)
            shutil.copyfile(f,cache/rel)
            print(f"[{i}/{len(files)}] {name}",flush=True)
            run("lean","-o",str(rel.with_suffix(".olean")),str(rel))
        for item in ("ProofCheck.lean","Signatures.lean","Audit.lean"):
            shutil.copyfile(ROOT/item,cache/item)
        run("lean","Signatures.lean")
        claims=re.findall(r"^#print axioms (\S+)",(cache/"ProofCheck.lean").read_text(encoding="utf-8"),re.M)
        check=run("lean","ProofCheck.lean")
        rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",check)
        require(len(set(claims))==len(claims)==116 and Counter(claims)==Counter(n for n,a in rows),
                "missing theorem check")
        for name,axioms in rows:
            require({x.strip() for x in axioms.split(",")} <= ALLOWED, f"axioms for {name}: {axioms}")
        print("Checked signatures and 116 axiom lists",flush=True)
        audit=run("lean","Audit.lean")
        seen=re.findall(r"^MODULE (\S+)$",audit,re.M)
        require(Counter(seen)==Counter(set(modules)-{"BLP"}), "audit scope")
        print(next(x for x in audit.splitlines() if x.startswith("AUDIT ")),flush=True)
        checked=[]
        for target in ("BLP","Double"):
            replay=run("leanchecker","-v",target)
            checked.extend(re.findall(r"^replaying (\S+)",replay,re.M))
        require(set(checked)==set(modules), "kernel replay scope")
        print("Kernel replay passed for all 61 modules.")


if __name__ == "__main__":
    main()
