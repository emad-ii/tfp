#!/usr/bin/env python3
"""Compile the native thermodynamics example and recheck it in an empty kernel."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

here = Path(__file__).resolve().parent
proof = here.parents[1] / "proof"
pin = "leanprover/lean4:v4.34.1"
commit = "5045d0056413266e57c625dcd7c365b10e377c52"
required_controls = (
    "control propext: kernel rejects absent constant; alias accepted in isolated admitted copy",
    "control Classical.choice: kernel rejects absent constant; alias accepted in isolated admitted copy",
    "control Quot.sound: kernel rejects absent constant; alias accepted in isolated admitted copy",
)

def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main() -> None:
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

    def source_for(m: str) -> Path:
        rel = Path(*m.split(".")).with_suffix(".lean")
        local = here / rel
        return local if local.is_file() else proof / rel

    env = {**os.environ, "ELAN_TOOLCHAIN": pin}
    env.pop("LEAN_SYSROOT", None)
    lean = Path(subprocess.check_output(["elan", "which", "lean"], env=env, text=True).strip()).resolve()
    prefix = Path(subprocess.check_output([str(lean), "--print-prefix"], env=env, text=True).strip()).resolve()
    env["LEAN_SYSROOT"] = str(prefix)
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    githash = subprocess.check_output([str(lean), "--githash"], env=env, text=True).strip()
    if githash != commit:
        raise RuntimeError(f"Expected Lean commit {commit}, got {githash!r}")

    with tempfile.TemporaryDirectory(prefix="tfp-thermo-") as d:
        scratch = Path(d).resolve()
        work = scratch / "build"
        work.mkdir()
        build_env = {**env, "LEAN_PATH": str(work), "LEAN_SRC_PATH": str(work)}
        sources: dict[str, Path] = {}
        deps: dict[str, set[str]] = {}
        def visit(m: str) -> None:
            if m in sources:
                return
            source = source_for(m)
            if not source.is_file():
                return
            sources[m] = source
            deps[m] = {x for line in re.findall(r"^import\s+([^\n]+)", source.read_text(), re.MULTILINE)
                       for x in line.split()
                       if source_for(x).is_file()}
            for n in sorted(deps[m]):
                visit(n)
        visit(name)
        def build(m: str) -> None:
            p = work / Path(*m.split(".")).with_suffix(".lean")
            p.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(sources[m], p)
            r = subprocess.run(
                [str(lean), "-j1", "-DwarningAsError=true", "-DgenInjectivity=false",
                 "-o", str(p.with_suffix(".olean")), str(p)],
                cwd=work, env=build_env, text=True, capture_output=True, check=False,
            )
            if r.returncode:
                raise RuntimeError(f"{m}\n{r.stdout}{r.stderr}")
        ready: set[str] = set()
        with ThreadPoolExecutor(3) as pool:
            while len(ready) < len(sources):
                group = sorted(m for m in sources if m not in ready and deps[m] <= ready)
                if not group:
                    raise RuntimeError("Cyclic local dependencies")
                list(pool.map(build, group))
                ready.update(group)

        audit = work / "KernelAudit.lean"
        shutil.copyfile(proof / audit.name, audit)
        lines = subprocess.check_output(
            [str(lean), "-DwarningAsError=true", "--run", str(audit), name],
            cwd=work, env=build_env, text=True,
        ).splitlines()

        combined_matches: list[list[str]] = []
        capstone_matches: list[list[str]] = []
        seen_checked: set[str] = set()
        for line in lines:
            fields = line.split("\t")
            if fields[0] == "combined":
                if len(fields) != 6:
                    raise RuntimeError(f"Malformed combined record: {line}")
                combined_matches.append(fields[1:])
            elif fields[0] == "checked":
                if len(fields) != 9:
                    raise RuntimeError(f"Malformed checked record: {line}")
                decl = fields[3]
                if decl in seen_checked:
                    raise RuntimeError(f"Duplicate checked record: {decl}")
                seen_checked.add(decl)
                if decl == root:
                    capstone_matches.append(fields[4:])
        if len(combined_matches) != 1 or len(capstone_matches) != 1:
            raise RuntimeError("Expected unique combined and capstone records")
        combined = combined_matches[0]
        capstone = capstone_matches[0]

        image_only = scratch / "image-only"
        image_only.mkdir()
        shutil.copyfile(work / "ZeroAxiomKernel.olean", image_only / "ZeroAxiomKernel.olean")
        shutil.copyfile(proof / audit.name, image_only / audit.name)
        image_env = {**env, "LEAN_PATH": str(image_only), "LEAN_SRC_PATH": str(image_only)}
        image_lines = subprocess.check_output(
            [str(lean), "-DwarningAsError=true", "--run", str(image_only / audit.name), "--verify-image"],
            cwd=image_only, env=image_env, text=True,
        ).splitlines()
        image_matches = [
            fields[1:]
            for line in image_lines
            for fields in (line.split("\t"),)
            if fields[0] == "image-verified" and len(fields) == 6
        ]
        if len(image_lines) != 1 or len(image_matches) != 1:
            raise RuntimeError("Expected unique image-verified record")
        image = image_matches[0]

        controls = [x for x in lines if x.startswith("control ")]
        if (combined != image
                or combined[1:] != ["0", "0", "0", "false"]
                or capstone[1:] != ["0", "0", "0", "false"]
                or len(controls) != len(required_controls)
                or set(controls) != set(required_controls)):
            raise RuntimeError("Unexpected kernel dependencies or missing controls")
        receipt = {"lean_commit": commit, "paper_sha256": sha(here / paper),
                   "sources": {m: sha(p) for m, p in sorted(sources.items())},
                   "auditor_sha256": sha(audit), "combined_declarations": int(combined[0]),
                   "capstone_declarations": int(capstone[0]), "axioms": 0, "quotient_primitive": False,
                   "kernel_image_reload": "passed", "negative_controls": controls}
        if args.receipt:
            args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
        else:
            expected = json.loads((here / saved).read_text())
            if receipt != expected:
                raise RuntimeError("Fresh receipt differs from the published receipt")
        print(f"PASS: {len(sources)} modules, {combined[0]} checked declarations, zero axioms.")

if __name__ == "__main__":
    main()
