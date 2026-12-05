"""Dependency-free integrity, provenance and example checks; not a Lean replay."""
import hashlib
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

root = Path(__file__).resolve().parent
paper, extra = root / "manuscript", root / "posterior-fibre"

def require(ok, what):
    if not ok:
        raise SystemExit("FAIL: " + what)

for package in (paper, extra):
    entries = (package / "SHA256SUMS.txt").read_text().splitlines()
    for entry in entries:
        digest, name = entry.split("  ", 1)
        path = (package / name).resolve()
        require(package in path.parents and path.is_file(), name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, name)
    print(f"{package.name}: {len(entries)} checked hashes", flush=True)

upstream = sorted((extra / "Foundation").glob("*.lean"))
require(len(upstream) == 18, "unexpected companion module set")
for path in upstream:
    if path.name != "PosteriorFibre.lean":
        require(path.read_bytes() == (paper / "lean/Foundation" / path.name).read_bytes(), path.name)
for name in ("lean-toolchain", "lake-manifest.json"):
    require((extra / name).read_bytes() == (paper / "lean" / name).read_bytes(), name)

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
subprocess.run([sys.executable, str(paper / "verification/check_map.py")], check=True)
