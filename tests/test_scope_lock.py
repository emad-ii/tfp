import copy
import json
from pathlib import Path
import unittest
import verify

ROOT = Path(__file__).resolve().parents[1]

class ScopeChecks(unittest.TestCase):
    def setUp(self):
        self.manifest = json.loads((ROOT / "docs/release.json").read_text())
        self.receipt = json.loads((ROOT / "proof/receipt.json").read_text())

    def test_release_targets_are_in_clean_kernel(self):
        verify.check_receipt(self.receipt, self.manifest)

    def test_missing_target_is_rejected(self):
        m = copy.deepcopy(self.manifest)
        m["results"][0]["targets"] = ["Missing.Witness"]
        with self.assertRaisesRegex(ValueError, "Missing clean checked theorem"):
            verify.check_receipt(self.receipt, m)

    def test_axiom_in_target_is_rejected(self):
        target = self.manifest["results"][8]["targets"][0]
        next(x for x in self.receipt["roots"] if x["name"] == target)["axioms"] = 1
        with self.assertRaisesRegex(ValueError, "Missing clean checked theorem"):
            verify.check_receipt(self.receipt, self.manifest)

    def test_softmax_supplement_is_audited(self):
        module = ROOT / "proof/Edition/OddsSoftmax.lean"
        imports = [x.strip() for x in module.read_text().splitlines()
                   if x.startswith("import ")]
        self.assertEqual(imports, ["import Edition.NatArithmetic"])
        target = self.manifest["supplements"][0]["targets"][0]
        row = next(x for x in self.receipt["roots"] if x["name"] == target)
        row["axioms"] = 1
        with self.assertRaisesRegex(ValueError, "Missing clean checked theorem"):
            verify.check_receipt(self.receipt, self.manifest)

    def test_missing_negative_control_is_rejected(self):
        self.receipt["negative_controls"].pop()
        with self.assertRaisesRegex(ValueError, "rejection tests missing"):
            verify.check_receipt(self.receipt, self.manifest)
