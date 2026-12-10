"""Replay the readable interface and inventory actual paper-statement dependencies."""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent / "manuscript" / "lean"
MAPS = ("PaperMap.lean", "CompanionMap.lean")

PROBE = """
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let declarations : Array Name := #[@@NAMES@@]
  for name in declarations do
    let some info := env.find? name | throwError "missing mapped declaration: {name}"
    let mut project : Array Name := #[]
    for dependency in info.type.getUsedConstants do
      if let some i := env.const2ModIdx[dependency]? then
        if (`Foundation).isPrefixOf modules[i]! then
          project := project.push dependency
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected axiom {ax} at {name}"
    logInfo m!"SURFACE|{name}|{project}"
"""


def render_inventory(output: str) -> str:
    rows = []
    for line in output.splitlines():
        if "SURFACE|" in line:
            _, name, raw = line.split("|", 2)
            refs = tuple(p.strip() for p in raw.strip()[1:-1].split(",") if p.strip())
            rows.append((name, tuple(sorted(refs))))
    return (
        "# Elaborated statement dependency inventory\n\n"
        "One row per distinct declaration in the numbered and companion maps. "
        "Names are direct project references in the elaborated type, not "
        "proof axioms or a transitive definition count. An empty row has "
        "no direct Foundation reference.\n\n"
        "| Lean declaration | Direct project symbols in its type |\n"
        "| --- | --- |\n"
        + "".join(
            f"| `{name}` | "
            + (", ".join(f"`{ref}`" for ref in refs) if refs else "None")
            + " |\n"
            for name, refs in rows
        )
    )


def main() -> None:
    cli = argparse.ArgumentParser()
    cli.add_argument("--cached", action="store_true", help="use matching LEAN_PATH build outputs")
    cli.add_argument("--write", action="store_true", help="regenerate the checked surface inventory")
    cli.add_argument("--negative-controls", action="store_true",
                     help="also check that three deliberate statement mutations are rejected")
    args = cli.parse_args()
    names = sorted({
        name
        for filename in MAPS
        for name in re.findall(r"^#check[ \t]+([\w.']+)", (LEAN_ROOT / filename).read_text(), re.M)
    })
    if not names:
        raise SystemExit("No mapped names found")
    compiler = "lean"
    if not args.cached:
        subprocess.run(["lake", "build", "Foundation"], cwd=LEAN_ROOT, check=True)
        compiler = subprocess.check_output(
            ["elan", "which", "lean"], cwd=LEAN_ROOT, text=True
        ).strip()
    with tempfile.TemporaryDirectory(prefix="tfp-statement-audit-") as d:
        tmp = Path(d)
        env = os.environ.copy()
        if not args.cached:
            result = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN_ROOT, text=True)
            env["LEAN_PATH"] = os.pathsep.join(
                str((LEAN_ROOT / p).resolve()) if not Path(p).is_absolute() else p
                for p in result.strip().split(os.pathsep) if p
            )
        env["LEAN_PATH"] = str(tmp) + os.pathsep + env.get("LEAN_PATH", "")
        lean = [compiler, "-DwarningAsError=true"]
        subprocess.run([*lean, "-o", str(tmp / "Statements.olean"), "Statements.lean"],
                       cwd=HERE, env=env, check=True)
        subprocess.run([*lean, "StatementAudit.lean"], cwd=HERE, env=env, check=True)
        for file in ("ProbabilityBridge.lean", "LoadBearing.lean"):
            subprocess.run([*lean, file], cwd=HERE, env=env, check=True)
        if args.negative_controls:
            original = (HERE / "Statements.lean").read_text()
            mutations = (
                ("def hiddenPremise : Prop := True", "non-theorem declaration"),
                ("theorem hiddenType : Foundation.MU (fun _ : Unit => True) "
                 "(fun a b => a = b) := ⟨(), (), trivial, rfl⟩", "project-local constant"),
                ("theorem unfinished : True := by sorry", "declaration uses"),
            )
            mutant = tmp / "Statements.lean"
            for content, signal in mutations:
                mutant.write_text(original + "\n" + content + "\n")
                build = subprocess.run([*lean, "-o", str(tmp / "Statements.olean"),
                                        "Statements.lean"], cwd=tmp, env=env,
                                       text=True, capture_output=True)
                result = build if build.returncode else subprocess.run(
                    [*lean, "StatementAudit.lean"], cwd=HERE, env=env,
                    text=True, capture_output=True
                )
                if not result.returncode or signal not in result.stdout + result.stderr:
                    raise SystemExit(f"Mutation not rejected as intended: {content}\n"
                                     + result.stdout + result.stderr)
            print("PASS: local alias, hidden Foundation vocabulary, and sorry are rejected.")
        probe = tmp / "Inventory.lean"
        probe.write_text(
            "import Foundation\nimport Lean.Elab.Command\n"
            "import Lean.Util.CollectAxioms\nimport Lean.Util.FoldConsts\n"
            + PROBE.replace("@@NAMES@@", ",\n  ".join("`" + name for name in names))
        )
        result = subprocess.run([*lean, str(probe)], cwd=tmp, env=env, text=True, capture_output=True)
        if result.returncode:
            raise SystemExit(result.stdout + result.stderr)
        raw = result.stdout
        inventory = render_inventory(raw)
        rows = [line for line in inventory.splitlines() if line.startswith("| `")]
        if len(rows) != len(names):
            raise SystemExit(f"Expected {len(names)} inventory rows, got {len(rows)}")
        body = HERE / "DECLARATIONS.md"
        if args.write:
            body.write_text(inventory)
        elif body.read_text() != inventory:
            raise SystemExit("Mapped definition footprints differ from the checked inventory")
        clean = sum(row.endswith("| None |") for row in rows)
        print(f"PASS: {len(names)} distinct mapped declarations: "
              f"{clean} use no direct project symbol; {len(names) - clean} use at least one.")


if __name__ == "__main__":
    main()
