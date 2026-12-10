import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]

class ReleaseChecks(unittest.TestCase):
    def test_exact_release(self):
        subprocess.run([sys.executable, "verify.py"], cwd=ROOT, check=True)

    def test_verification_notebook_loads_the_exact_artifact(self):
        p = ROOT / "notebooks/verify-the-cascade.ipynb"
        j = json.loads(p.read_text())
        code = [compile("".join(x["source"]), p.name, "exec") for x in j["cells"] if x["cell_type"] == "code"]
        env = {
          **os.environ,
          "TFP_SOURCE_ZIP": str(ROOT / "notebooks/artifacts/finite-cascade-source.zip"),
          "TFP_PAPER_PDF": str(ROOT / "manuscript/Intelligent Epistemology.pdf"),
        }
        subprocess.run([sys.executable, "-c", "import marshal,sys;exec(marshal.loads(bytes.fromhex(sys.argv[1])))",
                        __import__("marshal").dumps(code[0]).hex()], env=env, check=True)

    def test_exact_odds_stress_cases(self):
        subprocess.run([sys.executable, "tests/odds_controls.py"], cwd=ROOT, check=True)

    def test_exact_paired_mark_cases(self):
        subprocess.run([sys.executable, "tests/marked_type_controls.py"], cwd=ROOT, check=True)

    def test_reader_notebook_runs(self):
        p = ROOT / "notebooks/read-intelligent-epistemology.ipynb"
        j = json.loads(p.read_text())
        env = {}
        for x in j["cells"]:
            if x["cell_type"] == "code":
                exec(compile("".join(x["source"]), p.name, "exec"), env)

    def test_no_active_paper_pdf_mirrors(self):
        self.assertEqual(list((ROOT / "microsite/public/papers").glob("*.pdf")), [])
        self.assertTrue((ROOT / "manuscript/Intelligent Epistemology.pdf").is_file())
