"""Lock mathematical statements and their Lean targets, independently of headings."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "verification/paper-scope-lock.json"
KINDS = "theorem|lemma|corollary|proposition"
BEGIN = re.compile(r"^\\begin\{(" + KINDS + r")\}\[([^\]]+)\]", re.M)
HEADER = re.compile(r"^/- (Theorem|Lemma|Corollary|Proposition) (\d+\.\d+): (.*?) -/$")
CHECK = re.compile(r"^#check ([\w.]+)$")
SECTION = re.compile(r"^\\section\{", re.M)

def title_key(title):
    title = unicodedata.normalize("NFKC", title)
    return " ".join(title.replace("---", "—").replace("--", "–").replace("'", "’").split())

def extract(paper, mapping):
    rows, number, count = [], 0, 0
    for item in BEGIN.finditer(paper):
        sec = len(SECTION.findall(paper, 0, item.start()))
        if sec != number:
            number, count = sec, 0
        count += 1
        kind, title = item.groups()
        close = r"\end{" + kind + "}"
        end = paper.index(close, item.end()) + len(close)
        raw = paper[item.start():end].encode()
        rows.append(dict(kind=kind.capitalize(), number=f"{sec}.{count}", title=title,
                         statement=sha256(raw).hexdigest(), declarations=[]))
    index = 0
    cur = None
    for line in mapping.splitlines():
        if m := HEADER.fullmatch(line):
            if index == len(rows):
                raise ValueError("extra mapped heading")
            cur = rows[index]
            index += 1
            if (m[1], m[2], title_key(m[3])) != (cur["kind"], cur["number"], title_key(cur["title"])):
                raise ValueError(f"heading drift at {cur['number']}")
        elif line.startswith("#check"):
            name = CHECK.fullmatch(line)
            if cur is None or name is None:
                raise ValueError(f"unrecognised check {line}")
            cur["declarations"].append(name[1])
    if index != len(rows) or not all(r["declarations"] for r in rows):
        raise ValueError("incomplete Lean map")
    return rows

def compare(expected, actual):
    if len(expected) != len(actual):
        raise ValueError("numbered statement count changed")
    for a,b in zip(expected, actual):
        if a != b:
            key = next(k for k in a if a[k] != b[k])
            raise ValueError(f"claim {a['number']}: {key} differs from reviewed snapshot")

def main():
    paper = (ROOT / "Intelligent Epistemology.tex").read_text()
    mapping = (ROOT / "lean/PaperMap.lean").read_text()
    actual = extract(paper, mapping)
    compare(json.loads(LOCK.read_text()), actual)
    print(f"PASS: {len(actual)} statement bodies and {sum(len(r['declarations']) for r in actual)} ordered Lean references locked independently of headings.")

if __name__ == "__main__":
    try:
        main()
    except ValueError as e:
        sys.exit(f"FAIL: {e}")
