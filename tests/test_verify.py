"""Release verifier controls: python3 -m unittest discover -s tests -v."""

import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import verify


class PackageTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.package = Path(temp.name) / "fixture"
        self.package.mkdir()
        self.payloads = {"A directory/paper.tex": b"statement\n", "Proof.lean": b"theorem\n"}
        for name, payload in self.payloads.items():
            path = self.package / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(payload)
        self.inventory = len(self.payloads), verify.inventory_digest(self.payloads)
        self.rows = {name: self.row(name, payload) for name, payload in self.payloads.items()}
        self.manifest = self.package / verify.CHECKSUM_NAME
        self.write_rows(self.rows.values())

    @staticmethod
    def row(name, payload):
        return f"{hashlib.sha256(payload).hexdigest()}  {name}"

    def write_rows(self, rows):
        self.manifest.write_text("\n".join(rows) + "\n", encoding="utf-8")

    def check(self):
        return verify.verify_package(self.package, self.inventory)

    def test_vetted_set_survives_reordering_and_local_build_output(self):
        self.write_rows(reversed(self.rows.values()))
        for name in (".lake/build/Proof.olean", "paper.aux", "paper.log"):
            output = self.package / name
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes(b"local build")
        self.assertEqual(set(self.check()), set(self.payloads))

    def test_missing_manifest_entry_even_when_the_file_is_deleted(self):
        (self.package / "Proof.lean").unlink()
        self.write_rows([self.rows["A directory/paper.tex"]])
        with self.assertRaisesRegex(SystemExit, "path inventory mismatch"):
            self.check()

    def test_missing_expected_file(self):
        (self.package / "Proof.lean").unlink()
        with self.assertRaisesRegex(SystemExit, "missing or case-mismatched path"):
            self.check()

    def test_duplicate_including_case_alias(self):
        for name in ("Proof.lean", "proof.lean"):
            with self.subTest(name=name):
                self.write_rows([*self.rows.values(), self.row(name, b"theorem\n")])
                with self.assertRaisesRegex(SystemExit, "duplicate path"):
                    self.check()

    def test_joint_path_rename_with_same_payload(self):
        (self.package / "Proof.lean").rename(self.package / "Replacement.lean")
        self.write_rows([self.rows["A directory/paper.tex"], self.row("Replacement.lean", b"theorem\n")])
        with self.assertRaisesRegex(SystemExit, "path inventory mismatch"):
            self.check()

    def test_rejects_injected_path_and_noncanonical_names(self):
        for name in ("./Proof.lean", "nested/../Proof.lean", "../Proof.lean",
                     "/Proof.lean", "A directory//paper.tex", "A directory\\paper.tex",
                     "C:Proof.lean", "Proof.lean ", verify.CHECKSUM_NAME):
            with self.subTest(name=name):
                self.write_rows([*self.rows.values(), self.row(name, b"other")])
                with self.assertRaisesRegex(SystemExit, "non-canonical path"):
                    self.check()

    def test_malformed_row(self):
        for row in ("", "bad  Proof.lean", "0" * 64 + " Proof.lean"):
            with self.subTest(row=row):
                self.write_rows([row, *self.rows.values()])
                with self.assertRaisesRegex(SystemExit, "malformed checksum"):
                    self.check()

    def test_case_change_without_manifest_edit(self):
        path = self.package / "Proof.lean"
        temp = path.with_name("tmp.lean")
        path.rename(temp)
        temp.rename(path.with_name("proof.lean"))
        with self.assertRaisesRegex(SystemExit, "missing or case-mismatched path"):
            self.check()

    def test_identical_bytes_behind_symlink_still_fail(self):
        for name in ("Proof.lean", "A directory"):
            with self.subTest(name=name):
                original = self.package / name
                moved = self.package.parent / name
                original.rename(moved)
                try:
                    original.symlink_to(moved, target_is_directory=moved.is_dir())
                    with self.assertRaisesRegex(SystemExit, "symbolic link"):
                        self.check()
                finally:
                    if original.is_symlink():
                        original.unlink()
                    moved.rename(original)

    def test_rejects_manifest_symlink(self):
        target = self.package.parent / "actual-checksums.txt"
        self.manifest.rename(target)
        self.manifest.symlink_to(target)
        with self.assertRaisesRegex(SystemExit, "linked or case-mismatched manifest"):
            self.check()

    def test_rejects_byte_change(self):
        (self.package / "Proof.lean").write_bytes(b"changed\n")
        with self.assertRaisesRegex(SystemExit, "hash mismatch"):
            self.check()


class ReleaseTests(unittest.TestCase):
    def test_normal_entry(self):
        repo = Path(verify.__file__).resolve().parent
        proc = subprocess.run(
            [sys.executable, str(repo / "verify.py")],
            env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"},
            capture_output=True, text=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        expected = [f"{name}: {count} checked hashes"
                    for name, (count, _) in verify.PACKAGE_INVENTORIES.items()]
        for message in (*expected, "91 exact finite examples pass", "numbered kinds"):
            self.assertIn(message, proc.stdout)


if __name__ == "__main__":
    unittest.main()
