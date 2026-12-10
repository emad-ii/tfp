#!/usr/bin/env python3
"""Check the canonical paper package, or replay its Lean kernel audit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unicodedata
import zipfile

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "docs" / "release.json"
PACK = ROOT / "notebooks/artifacts/finite-cascade-source.zip"

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", action="store_true")
    args = parser.parse_args()
    m = json.loads(MANIFEST.read_text())
    for p, h in m["files"].items():
        if sha(ROOT / p) != h:
            raise ValueError(f"Release file hash differs: {p}")
    receipt = json.loads((ROOT / "proof/receipt.json").read_text())
    check_receipt(receipt, m)
    with zipfile.ZipFile(PACK) as archive:
        names = archive.namelist()
        if len(set(names)) != len(names) or set(names) != set(m["bundle_files"]):
            raise ValueError("Unexpected proof bundle inventory")
        for name, h in m["bundle_files"].items():
            if hashlib.sha256(archive.read(name)).hexdigest() != h or sha(ROOT / "proof" / name) != h:
                raise ValueError(f"Proof bundle mismatch: {name}")
    tex = (ROOT / "manuscript/Intelligent Epistemology.tex").read_text()
    labels = re.findall(r"\\begin\{checked\}\[([^\]]+)\]\\label\{([^}]+)\}", tex)
    if labels != [(x["title"], x["label"]) for x in m["results"]]:
        raise ValueError("Paper results differ from the proof map")
    for item in m.get("supplements", []):
        if r"\label{" + item["label"] + "}" not in tex:
            raise ValueError(f"Paper missing checked supplement {item['label']}")
    tool = shutil.which("pdftotext")
    if tool:
        text = subprocess.check_output([tool, str(ROOT / "manuscript/Intelligent Epistemology.pdf"), "-"], text=True)
        collapsed = " ".join(unicodedata.normalize("NFKC", text).split())
        for item in m.get("supplements", []):
            if item["title"] not in collapsed:
                raise ValueError(f"Rendered PDF missing checked supplement {item['title']}")
        last = -1
        for i, (title, _) in enumerate(labels, 1):
            marker = f"Result {i} ({title})"
            last = collapsed.find(marker, last + 1)
            if last < 0:
                raise ValueError(f"Rendered PDF missing or misorders {marker}")
    print(f"PASS: one canonical paper, {len(labels)} mapped results, {len(m['bundle_files'])} exact source files.")
    if args.kernel:
        with tempfile.TemporaryDirectory(prefix="tfp-verify-") as tmp:
            target = Path(tmp) / "fresh.json"
            image = Path(tmp) / "ZeroAxiomKernel.olean"
            subprocess.run([os.sys.executable, str(ROOT / "proof/kernel_driver.py"),
                            "--receipt", str(target), "--image", str(image)], check=True)
            fresh = json.loads(target.read_text())
            check_receipt(fresh, m)
            if fresh["sources"] != receipt["sources"]:
                raise ValueError("Fresh proof has different sources")
            if fresh["combined"] != receipt["combined"]:
                raise ValueError("Fresh proof has a different closure")
            print("PASS: a fresh Lean build and kernel reload checked the same proof closure.")

def check_receipt(receipt, manifest):
    if receipt["lean_commit"] != manifest["lean_commit"]:
        raise ValueError("Lean commit differs")
    if receipt["combined"] != manifest["closure"] or any(receipt["combined"][k] for k in ("axioms", "partial", "unsafe", "quotient_primitive")):
        raise ValueError("Kernel closure differs or has unwanted dependencies")
    if receipt["image"]["kernel_reload"] != "passed" or len(receipt["negative_controls"]) != 3:
        raise ValueError("Kernel reload or rejection tests missing")
    by_name = {x["name"]: x for x in receipt["roots"]}
    for result in manifest["results"] + manifest.get("supplements", []):
        for target in result["targets"]:
            x = by_name.get(target)
            if x is None or any(x[k] for k in ("axioms", "unsafe", "partial", "quotient_primitive")):
                raise ValueError(f"Missing clean checked theorem: {target}")
    for name, digest in receipt["sources"].items():
        if sha(ROOT / "proof" / name) != digest:
            raise ValueError(f"Audited source mismatch: {name}")

if __name__ == "__main__":
    run()
