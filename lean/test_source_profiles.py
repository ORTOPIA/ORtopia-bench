"""Integrity tests for the opt-in versioned source checker."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from whole import profile_check as profiles


class SourceComparisons(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.pid = "P0001"
        self.work = self.root / self.pid
        self.work.mkdir()
        replace = patch.object(profiles, "PROFILES", self.root)
        replace.start()
        self.addCleanup(replace.stop)
        def write(f,s):
            f.write_bytes(s)
            return profiles.digest(s)
        self.src = b"theorem exampleBase : True := True.intro\n#print axioms exampleBase\n"
        self.ext = b"theorem exampleCase : True := exampleBase\n#print axioms exampleCase\n"
        self.spec = dict(
            ast=write(self.work / "model.json",b"{}"), draft=write(self.root / "draft",b"source"),
            modules={"WholeReference.lean":write(self.work / "WholeReference.lean", b"import Init\n")},
            base=write(self.work / "Base.lean",self.src),
            extension=write(self.root / "P0001.lean",self.ext),
            extension_theorems=["exampleCase"],combined=profiles.digest(self.src + b"\n" + self.ext))
        self.book = {"core":{}, "problems": {self.pid:self.spec}}
        stub = patch.object(profiles.general_kernel, "CORE", ())
        stub.start()
        self.addCleanup(stub.stop)

    def validate(self, **kw):
        return profiles.validate(self.pid, self.root, self.book, **kw)

    def test_binding_and_no_prebuilt_modules(self):
        (self.work / "WholeReference.olean").write_bytes(b"unused")
        files, _, names=self.validate(draft=self.root / "draft")
        self.assertEqual([n for n,_ in files],["WholeReference.lean"])
        self.assertEqual(names,["exampleBase","exampleCase"])

    def test_draft(self):
        with self.assertRaises(ValueError):
            self.validate(draft=self.work / "model.json")

    def test_passed_model(self):
        with self.assertRaises(ValueError):
            self.validate(model=self.root / "draft")

    def test_frozen_model(self):
        (self.work / "model.json").write_bytes(b"{ }")
        with self.assertRaises(ValueError):
            self.validate()

    def test_proof_changed(self):
        (self.root / "P0001.lean").write_bytes(self.ext+b"\n")
        with self.assertRaises(ValueError):
            self.validate()

    def test_reference_changed(self):
        (self.work / "WholeReference.lean").write_bytes(b"")
        with self.assertRaises(ValueError):
            self.validate()

    def test_wrong_theorem(self):
        self.spec["extension_theorems"]=["notTheorem"]
        with self.assertRaises(ValueError):
            self.validate()

    def test_mismatched_problem_never_counts(self):
        for pid in ("../P0001","P9999"):
            r=profiles.check(pid,self.root,self.book,None)
            self.assertEqual(r["status"],"error")
            self.assertFalse(r["scoring"])
            self.assertNotIn("binding",r)

    def test_no_ambiguous_declarations(self):
        with self.assertRaises(ValueError):
            profiles.theorem_names(self.ext+self.ext)

    def test_no_unapproved_axioms(self):
        with self.assertRaises(ValueError):
            profiles.basis.rows.audit("'exampleCase' depends on axioms: [sorryAx]",["exampleCase"])

    def install_complete(self):
        folder = self.root / "complete"
        folder.mkdir()
        self.book["edition"] = profiles.COMPLETE
        self.spec["separation"] = "exampleCase"
        submission = b"import WholeReference\n"
        (self.work / "Submission.lean").write_bytes(submission)
        self.spec["modules"]["Submission.lean"] = profiles.digest(submission)
        ext = b"import Submission\n" + self.ext
        (folder / "P0001.lean").write_bytes(ext)
        self.spec["extension"] = profiles.digest(ext)
        self.spec["combined"] = profiles.digest(b"import Submission\n" + self.src + b"\n" + self.ext)

    def test_complete_import_order(self):
        self.install_complete()
        files, proof, names = self.validate()
        self.assertEqual(proof, b"import Submission\n" + self.src + b"\n" + self.ext)
        self.assertEqual(names, ["exampleBase", "exampleCase"])
        self.assertEqual(files[-1][0], "Submission.lean")

    def test_complete_requires_exact_submission(self):
        self.install_complete()
        (self.work / "Submission.lean").write_bytes(b"")
        with self.assertRaises(ValueError):
            self.validate()
        del self.spec["modules"]["Submission.lean"]
        with self.assertRaises(ValueError):
            self.validate()

    def test_complete_requires_audited_separation(self):
        self.install_complete()
        self.spec["separation"] = "exampleBase"
        with self.assertRaises(ValueError):
            self.validate()

    def test_standalone_profile_cannot_inherit_old_proof(self):
        self.install_complete()
        self.spec["base"] = None
        expected = b"import Submission\n\n" + self.ext
        self.spec["combined"] = profiles.digest(expected)
        self.assertEqual(self.validate()[1], expected)

    def test_complete_edition_never_falls_back(self):
        self.install_complete()
        (self.root / "complete" / "registry.json").write_bytes(b'{}')
        with self.assertRaises(ValueError):
            profiles.registry(True)

    def test_complete_drafts_bound_by_problem(self):
        self.install_complete()
        with patch.object(profiles, "registry", return_value=self.book), \
                patch.object(profiles.basis, "with_mathlib", return_value=None):
            (self.root / "P0001.txt").write_bytes(b"wrong draft")
            result = profiles.run(self.root, "lean", draft=self.root, complete=True)
        self.assertEqual(result["verified"], 0)
        self.assertIn("Changed profile input: P0001.txt", result["results"][0]["error"])
        self.assertNotIn("binding", result["results"][0])


if __name__=="__main__":
    unittest.main()
