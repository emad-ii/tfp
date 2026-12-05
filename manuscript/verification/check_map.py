"""Compare numbered mathematical headings in the TeX, Lean, and manuscript ledger.

If pdftotext is installed, check the rendered headings as well. The
kernel checks of the declaration signatures are a separate Lean target.
"""
from pathlib import Path
import re
import shutil
import subprocess
import sys
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
PAPER = next(
    p
    for p in (
        ROOT / "Intelligent Epistemology.tex",
        ROOT / "mu-revision" / "Intelligent_Epistemology_MU_Revised.tex",
    )
    if p.is_file()
)
NUMBERED = r"Theorem|Lemma|Corollary|Proposition"


def title_key(title):
    """Normalize TeX and Unicode presentations of the same printed title."""
    title = unicodedata.normalize("NFKC", title)
    title = title.replace("---", "—").replace("--", "–").replace("'", "’")
    return " ".join(title.split())


section = count = 0
numbered = []
for line in PAPER.read_text().splitlines():
    if line.startswith(r"\section{"):
        section += 1
        count = 0
    item = re.match(r"^\\begin\{(theorem|lemma|corollary|proposition)\}\[([^\]]+)\]", line)
    if item:
        count += 1
        numbered.append((item[1].capitalize(), f"{section}.{count}", title_key(item[2])))

ledger = [
    (kind, number, title_key(title))
    for kind, number, title in re.findall(
        rf"^\| ({NUMBERED}) (\d+\.\d+): (.*?) \| Checked \|",
        (ROOT / "CLAIMS.md").read_text(),
        re.M,
    )
]

theorems = {}
current = None
for line in (ROOT / "lean/PaperMap.lean").read_text().splitlines():
    item = re.match(rf"^/- ({NUMBERED}) (\d+\.\d+): (.*?) -/$", line)
    if item:
        current = (item[1], item[2], title_key(item[3]))
        if current in theorems:
            sys.exit(f"Duplicate Lean entry: {current}")
        theorems[current] = []
    elif line.startswith("#check "):
        if not current:
            sys.exit("Unassigned declaration")
        theorems[current].append(line.split(" ", 1)[1])


def verify_heading_order(actual, kind):
    if numbered != actual:
        for expected, found in zip(numbered, actual):
            if expected != found:
                sys.exit(f"{kind}: expected {expected}, got {found}")
        sys.exit(f"{kind}: expected {len(numbered)} entries, got {len(actual)}")


verify_heading_order(ledger, "Scope ledger")
verify_heading_order(list(theorems), "Lean index")
if not all(theorems.values()):
    sys.exit("Lean index contains an unmapped heading")

refs = [ref for targets in theorems.values() for ref in targets]
imported = {"Foundation"}
queue = ["Foundation"]
while queue:
    mod = queue.pop()
    module = (ROOT / "lean" / Path(*mod.split("."))).with_suffix(".lean")
    for line in module.read_text().splitlines():
        for child in re.findall(r"^import +(Foundation(?:\.[\w]+)*)\b", line):
            if child not in imported:
                imported.add(child)
                queue.append(child)
local = {"Foundation." + p.stem for p in (ROOT / "lean/Foundation").glob("*.lean")}
if local - imported:
    sys.exit(f"Source files not imported: {sorted(local - imported)}")

print(
    f"PASS: {len(numbered)} numbered kinds, numbers and titles agree; "
    f"{len(refs)} declaration references, {len(set(refs))} distinct targets; "
    f"all {len(local)} local Foundation modules imported."
)

if tool := shutil.which("pdftotext"):
    pdf = PAPER.with_suffix(".pdf")
    if pdf.is_file():
        text = title_key(subprocess.check_output([tool, "-raw", str(pdf), "-"], text=True))
        start = 0
        for kind, number, title in numbered:
            heading = f"{kind} {number} ({title})"
            index = text.find(heading, start)
            if index == -1:
                sys.exit(f"Rendered heading not found in order: {heading}")
            start = index + len(heading)
        print(f"PASS: all {len(numbered)} numbered headings occur in PDF order.")
