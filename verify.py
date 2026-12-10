"""Dependency-free integrity, provenance and example checks; not a Lean replay."""
import argparse
import hashlib
import re
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

# Pin the shipped path set independently of its per-file hashes so removing a
# file and its checksum row together still fails. New release files require an
# intentional update here; ordinary content updates do not. The path set is
# independent of Git and excludes unshipped files (e.g. .lake build products).
PACKAGE_INVENTORIES = {
    "manuscript": (116, "0919e5628d22db5370eb8b20179e98a6dac257bbb41934693d456bae3170f6f8"),
    "posterior-fibre": (25, "f357a858eabaedfbdee8b0bcb6249eca79732d2cbee4f85f2a4f4929e95dce07"),
}
CHECKSUM_NAME = "SHA256SUMS.txt"


def require(ok, what):
    if not ok:
        raise SystemExit("FAIL: " + what)


def inventory_digest(names):
    """Hash the sorted, newline-delimited UTF-8 inventory (not file bytes)."""
    return hashlib.sha256("".join(f"{name}\n" for name in sorted(names)).encode("utf-8")).hexdigest()


def verify_package(package, expected_inventory):
    """Check manifest syntax, completeness and bytes; return the verified entries."""
    label = package.name
    require(package.is_dir() and not package.is_symlink()
            and label in {entry.name for entry in package.parent.iterdir()},
            f"{label}: missing, linked or case-mismatched package directory")
    manifest = package / CHECKSUM_NAME
    names = {entry.name for entry in package.iterdir()}
    require(CHECKSUM_NAME in names and manifest.is_file() and not manifest.is_symlink(),
            f"{label}: missing, linked or case-mismatched manifest")
    entries, folded = {}, set()
    lines = manifest.read_text(encoding="utf-8").split("\n")
    if lines[-1] == "":
        lines.pop()
    for line_no, entry in enumerate(lines, 1):
        digest, sep, name = entry.partition("  ")
        loc = f"{label}/{CHECKSUM_NAME}:{line_no}"
        require(sep and re.fullmatch(r"[0-9a-f]{64}", digest), f"{loc}: malformed checksum")
        parts = name.split("/")
        require(
            name.casefold() != CHECKSUM_NAME.casefold()
            and "\\" not in name and ":" not in name
            and name.isprintable()
            and all(part not in ("", ".", "..") and part == part.strip() for part in parts),
            f"{loc}: non-canonical path {name!r}",
        )
        require(name.casefold() not in folded, f"{loc}: duplicate path {name!r}")
        folded.add(name.casefold())
        entries[name] = digest
    require(
        (len(entries), inventory_digest(entries)) == expected_inventory,
        f"{label}: shipped path inventory mismatch (missing, added or renamed entries)",
    )

    # A case-insensitive host can open a misspelled name. Compare the actual
    # directory entries as well, and reject links at every level.
    directory_names = {package: names}
    for name, expected_digest in entries.items():
        path = package
        for part in name.split("/"):
            if path not in directory_names:
                require(path.is_dir(), f"{label}/{name}: non-directory path component")
                directory_names[path] = {child.name for child in path.iterdir()}
            require(part in directory_names[path], f"{label}/{name}: missing or case-mismatched path")
            path = path / part
            require(not path.is_symlink(), f"{label}/{name}: symbolic link")
        require(path.is_file(), f"{label}/{name}: not a regular file")
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
        require(digest.hexdigest() == expected_digest, f"{label}/{name}: hash mismatch")
    return entries


def verify_kernel(paper):
    lean = paper / "lean"
    subprocess.run(["lake", "build", "Foundation"], cwd=lean, check=True)
    base = ["lake", "env", "lean", "-DwarningAsError=true"]
    subprocess.run([*base, "StrictAudit.lean"], cwd=lean, check=True)
    actual = subprocess.check_output([*base, "PaperMap.lean"], cwd=lean, text=True)
    expected = (paper / "verification/final-paper-signatures.log").read_text()
    require(actual == expected, "elaborated Lean signatures differ from the reviewed receipt")
    actual_companion = subprocess.check_output([*base, "CompanionMap.lean"], cwd=lean, text=True)
    expected_companion = (paper / "verification/final-companion-signatures.log").read_text()
    require(actual_companion == expected_companion, "companion Lean signatures differ from the reviewed receipt")
    print("PASS: full kernel replay, strict axiom audit, and exact numbered and companion signatures.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--kernel", action="store_true", help="build and replay the pinned Lean proofs")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    paper, extra = root / "manuscript", root / "posterior-fibre"
    packages = {}
    for package in (paper, extra):
        entries = verify_package(package, PACKAGE_INVENTORIES[package.name])
        packages[package.name] = entries
        print(f"{package.name}: {len(entries)} checked hashes", flush=True)
    manuscript_entries, companion_entries = packages[paper.name], packages[extra.name]

    upstream = sorted(
        extra / name for name in companion_entries
        if name.startswith("Foundation/") and name.count("/") == 1 and name.endswith(".lean")
    )
    require(len(upstream) == 18, "unexpected companion module set")
    for path in upstream:
        if path.name != "PosteriorFibre.lean":
            name = f"lean/Foundation/{path.name}"
            require(name in manuscript_entries, f"manuscript does not ship counterpart: {name}")
            require(path.read_bytes() == (paper / name).read_bytes(), f"shared Lean source differs: {name}")
    for name in ("lean-toolchain", "lake-manifest.json"):
        require(name in companion_entries and f"lean/{name}" in manuscript_entries,
                f"missing shipped dependency pin: {name}")
        require((extra / name).read_bytes() == (paper / "lean" / name).read_bytes(),
                f"dependency pins differ: {name}")

    for n in range(13):
        for k in range(n + 1):
            like = F(1, 2) ** n
            rival = F(3, 4) ** k * F(1, 4) ** (n-k)
            weights = [F(3,8)*like, F(1,8)*like, F(1,2)*rival]
            post = [w/sum(weights) for w in weights]
            target = [F(3,4), F(1,4), F(0)]
            require(post[0] == 3*post[1], "within-class odds")
            variation = max(abs(sum(post[i]-target[i] for i in range(3) if mask & (1<<i))) for mask in range(8))
            require(variation == post[2], "sharp event bound")
    print("17 shared Lean sources and dependency pins match; 91 exact finite examples pass.", flush=True)
    checker = "verification/check_map.py"
    require(checker in manuscript_entries, f"missing shipped map checker: {checker}")
    report = subprocess.run([sys.executable, str(paper / checker)])
    require(report.returncode == 0, "paper-to-Lean map check failed")
    lock = "verification/scope_lock.py"
    require(lock in manuscript_entries, "missing numbered-statement lock")
    subprocess.run([sys.executable, str(paper / lock)], check=True)
    if args.kernel:
        verify_kernel(paper)


if __name__ == "__main__":
    try:
        main()
    except (OSError, UnicodeError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"FAIL: {exc}") from None
