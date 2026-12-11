#!/usr/bin/env python3
"""Compile the native thermodynamics example and recheck it in an empty kernel."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile

here = Path(__file__).resolve().parent
proof = here.parents[1] / "proof"
pin = "leanprover/lean4:v4.34.1"
commit = "5045d0056413266e57c625dcd7c365b10e377c52"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--receipt", type=Path)
    ap.add_argument("--one-exchange", action="store_true",
                    help="audit the illustrated partial-swap companion")
    args = ap.parse_args()
    name = "OneExchange" if args.one_exchange else "ThermalFamily"
    root = ("OneExchange.bath_mix_contraction" if args.one_exchange else
            "ThermalFamily.thermal_cascade")
    paper = "one-exchange-four-laws.pdf" if args.one_exchange else "thermodynamics.pdf"
    saved = "one-exchange-receipt.json" if args.one_exchange else "native-receipt.json"

    def source_for(m):
        rel = Path(*m.split(".")).with_suffix(".lean")
        local = here / rel
        return local if local.is_file() else proof / rel
    env = {**os.environ, "ELAN_TOOLCHAIN": pin}
    lean = Path(subprocess.check_output(["elan", "which", "lean"], env=env, text=True).strip()).resolve()
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    version = subprocess.check_output([lean, "--version"], env=env, text=True)
    if commit not in version:
        raise RuntimeError(version)
    with tempfile.TemporaryDirectory(prefix="tfp-thermo-") as d:
        work = Path(d)
        env["LEAN_PATH"] = str(work)
        env["LEAN_SRC_PATH"] = str(work)
        sources = {}
        deps = {}
        def visit(m):
            if m in sources:
                return
            source = source_for(m)
            if not source.is_file():
                return
            sources[m] = source
            deps[m] = {x for line in re.findall(r"^import\s+([^\n]+)",source.read_text(),re.M)
                       for x in line.split()
                       if source_for(x).is_file()}
            for n in sorted(deps[m]):
                visit(n)
        visit(name)
        def build(m):
            p = work / Path(*m.split(".")).with_suffix(".lean")
            p.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(sources[m], p)
            r = subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o", p.with_suffix(".olean"), p],
                               cwd=work, env=env, text=True, capture_output=True)
            if r.returncode:
                raise RuntimeError(f"{m}\n{r.stdout}{r.stderr}")
        ready = set()
        with ThreadPoolExecutor(3) as pool:
            while len(ready) < len(sources):
                group = sorted(m for m in sources if m not in ready and deps[m] <= ready)
                if not group:
                    raise RuntimeError("Cyclic local dependencies")
                list(pool.map(build, group))
                ready.update(group)
        audit = work / "KernelAudit.lean"
        shutil.copyfile(proof / audit.name, audit)
        def check(*opts):
            return subprocess.check_output([lean,"--run",audit,*opts],cwd=work,env=env,text=True).splitlines()
        lines = check(name)
        combined = next(x.split("\t")[1:] for x in lines if x.startswith("combined\t"))
        capstone = next(x.split("\t")[4:] for x in lines if x.startswith("checked\t") and x.split("\t")[3]==root)
        image = next(x.split("\t")[1:] for x in check("--verify-image") if x.startswith("image-verified\t"))
        controls = [x for x in lines if x.startswith("control ")]
        if combined != image or combined[1:] != ["0","0","0","false"] or capstone[1:] != ["0","0","0","false"] or len(controls) != 3:
            raise RuntimeError("Unexpected kernel dependencies or missing controls")
        receipt = {"lean_commit":commit, "paper_sha256":sha(here/paper),
                   "sources":{m:sha(p) for m,p in sorted(sources.items())},
                   "auditor_sha256":sha(audit), "combined_declarations":int(combined[0]),
                   "capstone_declarations":int(capstone[0]), "axioms":0, "quotient_primitive":False,
                   "kernel_image_reload":"passed", "negative_controls":controls}
        if args.receipt:
            args.receipt.write_text(json.dumps(receipt,indent=2)+"\n")
        else:
            expected=json.loads((here/saved).read_text())
            if receipt != expected:
                raise RuntimeError("Fresh receipt differs from the published receipt")
        print(f"PASS: {len(sources)} modules, {combined[0]} checked declarations, zero axioms.")

if __name__=="__main__":
    main()
