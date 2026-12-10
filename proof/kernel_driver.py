#!/usr/bin/env python3
"""Rebuild the edition and recheck all logical declarations in fresh Lean kernels."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.34.1"
LEAN_VERSION = "4.34.1"
LEAN_COMMIT = "5045d0056413266e57c625dcd7c365b10e377c52"
IMAGE_NAME = "ZeroAxiomKernel.olean"


def discover():
    sources = {}
    for tree in ("Foundation", "Edition"):
        files = sorted((ROOT / tree).rglob("*.lean"))
        if not files:
            raise SystemExit(f"No sources in {tree}")
        root_module = ROOT / (tree + ".lean")
        if root_module.exists():
            files.append(root_module)
        for file in files:
            relative = file.relative_to(ROOT)
            module = ".".join(relative.with_suffix("").parts)
            if module in sources:
                raise SystemExit(f"Duplicate module {module}")
            sources[module] = relative
    for file in sorted(ROOT.glob("*.lean")):
        if file.name not in {"KernelAudit.lean", "Edition.lean", "Foundation.lean"}:
            sources[file.stem] = file.relative_to(ROOT)
    return sources


def lean_binary():
    if (ROOT / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise SystemExit("lean-toolchain differs from the edition pin")
    if os.environ.get("LEAN"):
        return Path(shutil.which(os.environ["LEAN"]) or os.environ["LEAN"]).absolute()
    name = subprocess.check_output(["elan", "which", "lean"], cwd=ROOT,
        env={**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN}, text=True)
    return Path(name.strip()).resolve()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def atomic_write(path, data):
    path = path.absolute()
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        temp = Path(f.name)
        try:
            f.write(data)
            f.flush()
            temp.replace(path)
        finally:
            temp.unlink(missing_ok=True)


def command(lean, work, env, *args, echo=False):
    result = subprocess.run([lean, *args], cwd=work, env=env, text=True,
                            stdout=subprocess.PIPE)
    if (echo or result.returncode) and result.stdout:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def build_order(lean, directory, env, sources, prefix):
    dependencies = {}
    for module, relative in sorted(sources.items()):
        local = set()
        for line in command(lean, directory, env, "--deps", relative).splitlines():
            dep = Path(line).resolve()
            if dep.is_relative_to(directory):
                imported = ".".join(dep.relative_to(directory).with_suffix("").parts)
                if imported not in sources:
                    raise SystemExit(f"{module}: unregistered local dependency {imported}")
                local.add(imported)
            elif not dep.is_relative_to(prefix / "lib" / "lean"):
                raise SystemExit(f"{module}: external dependency {dep}")
        dependencies[module] = local
    order = []
    while len(order) < len(sources):
        ready = sorted(m for m in sources if m not in order and dependencies[m].issubset(order))
        if not ready:
            raise SystemExit(f"Unresolved import cycle: {sorted(set(sources) - set(order))}")
        order.extend(ready)
    return order


def tool_environment(scratch):
    lean = lean_binary()
    env = {**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN}
    env.pop("LEAN_SYSROOT", None)
    prefix = Path(command(lean, scratch, env, "--print-prefix").strip()).resolve()
    env["LEAN_SYSROOT"] = str(prefix)
    if (command(lean, scratch, env, "--short-version").strip() != LEAN_VERSION
            or command(lean, scratch, env, "--githash").strip() != LEAN_COMMIT):
        raise SystemExit("Lean binary differs from the pinned version or commit")

    version = command(lean, scratch, env, "--version").strip()
    print(version, flush=True)
    return lean, env, prefix, version


def check_image(lean, env, scratch, image_blob, auditor):
    verification = scratch / "image-only"
    verification.mkdir()
    (verification / IMAGE_NAME).write_bytes(image_blob)
    (verification / "KernelAudit.lean").write_bytes(auditor)
    verify_env = {**env, "LEAN_PATH": str(verification), "LEAN_SRC_PATH": str(verification)}
    verified = command(lean, verification, verify_env, "-DwarningAsError=true", "--run",
                       "KernelAudit.lean", "--verify-image", echo=True)
    tag, size, axioms, unsafe, partial, quotient = verified.strip().split("\t")
    if tag != "image-verified" or (axioms, unsafe, partial) != ("0", "0", "0"):
        raise SystemExit("Unexpected kernel image receipt")
    client = """prelude
import ZeroAxiomKernel
#check Foundation.mu_of_reflexive
example {P : Type} (C : P → Prop) (V : P → P → Prop)
    (refl : ∀ p, V p p) (w : Exists C) : Foundation.MU C V :=
  Foundation.mu_of_reflexive C V refl w
"""
    if quotient == "true":
        client += """example {a b : Type} (r : a → a → Prop) (f : a → b)
    (h : ∀ x y, r x y → Eq (f x) (f y)) (x : a) :
    Eq (Quot.lift f h (Quot.mk r x)) (f x) := Eq.refl _
"""
    (verification / "ImageClient.lean").write_text(client)
    command(lean, verification, verify_env, "-DwarningAsError=true", "ImageClient.lean")
    print(f"stripped image sha256={digest(image_blob)}; prelude client passed", flush=True)
    return int(size)


def run_replay(scratch, receipt_path, image_path):
    lean, env, prefix, version = tool_environment(scratch)
    sources = discover()
    snapshot = {rel: (ROOT / rel).read_bytes() for rel in sources.values()}
    auditor = (ROOT / "KernelAudit.lean").read_bytes()
    receipt = {
        "schema": 1, "toolchain": TOOLCHAIN, "version": version, "lean_commit": LEAN_COMMIT,
        "audit_sha256": digest(auditor), "runner_sha256": digest(Path(__file__).read_bytes()),
        "sources": {str(rel): digest(data) for rel, data in sorted(snapshot.items())},
        "logical_compile_options": ["-DwarningAsError=true", "-DgenInjectivity=false"],
        "roots": [], "combined_members": [], "runtime_companions_excluded": [],
        "stock_only_declarations": [], "negative_controls": [],
    }
    host_names, logical_names = {}, set()
    image_blob = None
    for profile in ("stock", "logical"):
        work = scratch / profile
        work.mkdir()
        local_env = {**env, "LEAN_PATH": str(work), "LEAN_SRC_PATH": str(work)}
        for relative, data in snapshot.items():
            target = work / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        (work / "KernelAudit.lean").write_bytes(auditor)
        for name in sources:
            if "." not in name:
                (work / name).mkdir(exist_ok=True)
        order = build_order(lean, work, local_env, sources, prefix)
        options = ["-DwarningAsError=true"]
        if profile == "logical":
            options = receipt["logical_compile_options"]
            receipt["module_order"] = order
        for module in order:
            relative = sources[module]
            print(f"build {profile} {module} sha256={digest(snapshot[relative])}", flush=True)
            command(lean, work, local_env, *options, "-o", relative.with_suffix(".olean"), relative)
        checker = ["-DwarningAsError=true", "--run", "KernelAudit.lean"]
        if profile == "stock":
            lines = command(lean, work, local_env, *checker, "--host-inventory", *order)
            for line in lines.splitlines():
                tag, origin, kind, name = line.split("\t")
                assert tag == "host" and name not in host_names
                host_names[name] = {"module": origin, "kind": kind, "name": name}
            if not host_names:
                raise SystemExit("Empty stock-module inventory")
            continue
        print("checked columns: module, kind, name, kernel count, axioms, unsafe, partial, quotient primitive",
              flush=True)
        lines = command(lean, work, local_env, *checker, *order)
        for line in lines.splitlines():
            fields = line.split("\t")
            if fields[0] != "member":
                print(line, flush=True)
            if fields[0] == "checked":
                _, module, kind, name, size, axioms, unsafe, partial, quotient = fields
                assert name not in logical_names
                logical_names.add(name)
                receipt["roots"].append({"module": module, "kind": kind, "name": name,
                    "kernel_count": int(size), "axioms": int(axioms), "unsafe": int(unsafe),
                    "partial": int(partial), "quotient_primitive": quotient == "true"})
            elif fields[0] == "member":
                _, module, kind, name = fields
                receipt["combined_members"].append({"module": module, "kind": kind, "name": name})
            elif fields[0] == "runtime-extra":
                _, module, name, safe_parent = fields
                logical_names.add(name)
                receipt["runtime_companions_excluded"].append(
                    {"module": module, "name": name, "safe_definition": safe_parent})
            elif fields[0] == "combined":
                _, count, axioms, unsafe, partial, quotient = fields
                receipt["combined"] = {"kernel_count": int(count), "axioms": int(axioms),
                    "unsafe": int(unsafe), "partial": int(partial), "quotient_primitive": quotient == "true"}
            elif line.startswith("control "):
                receipt["negative_controls"].append(line)
            elif fields[0] != "complete":
                raise SystemExit(f"Unexpected kernel audit output: {line}")
        image_blob = (work / IMAGE_NAME).read_bytes()

    receipt["stock_only_declarations"] = [host_names[n] for n in sorted(host_names.keys() - logical_names)]
    receipt["runtime_companions_excluded"].sort(key=lambda d: d["name"])
    members = {r["name"] for r in receipt["combined_members"]}
    assert len(members) == receipt["combined"]["kernel_count"]
    assert all(r["name"] in members for r in receipt["roots"])
    assert all(r["name"] not in members for category in ("stock_only_declarations", "runtime_companions_excluded")
               for r in receipt[category])
    assert len(receipt["negative_controls"]) == 3

    # Reopen the image from an isolated source path in a separate Lean process.
    if check_image(lean, env, scratch, image_blob, auditor) != len(members):
        raise SystemExit("Reopened image has a different kernel declaration count")
    receipt["image"] = {"module": "ZeroAxiomKernel", "imports": [], "extension_entries": 0,
                        "sha256": digest(image_blob), "kernel_reload": "passed",
                        "prelude_client": "passed"}
    if image_path:
        atomic_write(image_path, image_blob)
    if receipt_path:
        atomic_write(receipt_path, (json.dumps(receipt, indent=2, ensure_ascii=False) + "\n").encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, help="write the complete JSON receipt after all checks")
    parser.add_argument("--image", type=Path, help="save the rechecked module as ZeroAxiomKernel.olean")
    parser.add_argument("--verify-image", type=Path,
                        help="recheck an already saved image and a fresh client without rebuilding")
    args = parser.parse_args()
    if args.verify_image and (args.receipt or args.image):
        parser.error("--verify-image cannot be combined with output options")
    if args.image and args.image.name != IMAGE_NAME:
        parser.error(f"--image must have basename {IMAGE_NAME}")
    with tempfile.TemporaryDirectory(prefix="epistemology-kernel-") as tmp:
        scratch = Path(tmp).resolve()
        if args.verify_image:
            lean, env, _, _ = tool_environment(scratch)
            check_image(lean, env, scratch, args.verify_image.read_bytes(), (ROOT / "KernelAudit.lean").read_bytes())
        else:
            run_replay(scratch, args.receipt, args.image)


if __name__ == "__main__":
    main()
