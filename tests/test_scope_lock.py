"""Reject scope mutations even when the printed theorem titles survive."""
import importlib.util
import json
from pathlib import Path
import unittest

PAPER = Path(__file__).resolve().parents[1] / "manuscript"
spec = importlib.util.spec_from_file_location("scope_lock", PAPER / "verification/scope_lock.py")
lock = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lock)


class ScopeLockTests(unittest.TestCase):
    def setUp(self):
        self.paper = (PAPER / "Intelligent Epistemology.tex").read_text()
        self.map = (PAPER / "lean/PaperMap.lean").read_text()
        self.expected = json.loads((PAPER / "verification/paper-scope-lock.json").read_text())

    def verify(self, paper, mapping):
        lock.compare(self.expected, lock.extract(paper, mapping))

    def test_all_numbered_claims_and_their_targets(self):
        self.verify(self.paper, self.map)

    def test_preserving_heading_does_not_hide_stronger_statement(self):
        bad = self.paper.replace("a sound assertion that no consistent inference",
                                 "an assertion that no consistent inference", 1)
        self.assertNotEqual(bad, self.paper)
        with self.assertRaisesRegex(ValueError, r"claim 2\.2: statement"):
            self.verify(bad, self.map)

    def test_named_unrelated_existing_theorem_does_not_satisfy_crosswalk(self):
        bad = self.map.replace("#check Foundation.Root.Consequence.no_sound_denial",
                                "#check Foundation.Root.token_mu", 1)
        self.assertNotEqual(bad, self.map)
        with self.assertRaisesRegex(ValueError, r"claim 2\.2: declarations"):
            self.verify(self.paper, bad)

    def test_dropping_boundary_witness_is_detected(self):
        bad = self.map.replace("#check Foundation.Root.denial_consistency_countermodel\n", "", 1)
        self.assertNotEqual(bad, self.map)
        with self.assertRaisesRegex(ValueError, r"claim 2\.2: declarations"):
            self.verify(self.paper, bad)
