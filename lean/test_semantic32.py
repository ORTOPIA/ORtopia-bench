"""Semantic proof replays do not replace the strict or manuscript verdict."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import subprocess

from unified import semantic32, templates
from whole import basis

FIXED = ("WholeReference", {"fixed": "WholeReference.model p"})
COMPILER = basis.rows.LeanWithImports("lean", ())


def audit(names):
    return "".join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for n in names)


class SemanticChecks(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        for filename in ("Submission.lean", "Submission.olean", "WholeReference.lean", "WholeReference.olean"):
            (self.work / filename).write_bytes(filename.encode())

    def check(self, pid, log=None):
        chain = semantic32._chain(pid)
        _, _, names = semantic32._gate(pid, chain["Repair"])
        if log is None:
            log = audit(names)
        with patch.object(basis.rows, "run_lean", side_effect=[""] * (len(chain)-1) + [log]):
            return semantic32.check_ready(pid, self.work, COMPILER, FIXED)

    def test_registry_and_imports(self):
        scopes = Counter()
        self.assertEqual(len(semantic32.supported()), sum(len(v.split()) for v in semantic32._SCOPES.values()))
        for pid in semantic32.supported():
            with self.subTest(pid=pid):
                chain = semantic32._chain(pid)
                self.assertEqual(list(chain)[-1], "Repair")
                self.assertFalse(set(chain) & {"Submission", "WholeReference", "InputContract"})
                self.assertIn(b"import Submission", b"\n".join(chain.values()))
                code, claim, names = semantic32._gate(pid, chain["Repair"])
                if semantic32._SCOPE[pid] not in semantic32._LOCAL:
                    self.assertIn("PlanGraph.Equivalent", claim)
                    self.assertIn(b"_root_.submitted u).sense", code)
                    self.assertIn("Audit72.compared32" if pid == "P0072" else "R15.compared32", names)
                else:
                    self.assertNotIn("R15.compared32", names)
                for name in names:
                    self.assertEqual(code.count(b"#print axioms " + name.encode()), 1)
                scopes[semantic32._SCOPE[pid]] += 1
        self.assertEqual(set(scopes), set(semantic32._LIMITS))

    def test_submitted_coordinates_checked_before_decoding(self):
        for pid in semantic32._FIRST | semantic32._IDENTITY:
            with self.subTest(pid=pid):
                code, _, names = semantic32._gate(pid, semantic32._chain(pid)["Repair"])
                self.assertIn("R15.observed32", names)
                observed = b"Prod.fst x" if pid in semantic32._FIRST else b"x"
                self.assertIn(b"_root_.submitted u).observe d x = " + observed, code)
                self.assertIsNone(self.check(pid, audit(names[:-1])))

    def test_raw_and_interpreted_goals_are_separate(self):
        for pid, match, scope in (
            ("P0058", "(output p)", "lossless-decoder"),
            ("P0526", "(interpret w00 (_root_.submitted p))", "standard-interpretation"),
            ("P0531", "(interpreted (_root_.submitted p))", "standard-interpretation"),
            ("P0027", "(corrected p)", "domain-restricted"),
            ("P0072", "(Audit72.bounded32 p)", "domain-restricted"),
        ):
            with self.subTest(pid=pid):
                info = self.check(pid)
                self.assertIn(match, info["claim"])
                self.assertEqual((info["status"], info["scope"]), ("equivalent", scope))
                self.assertTrue(info["applies_to_submission"])
                self.assertFalse(info["certifies_manuscript"])
                self.assertNotIn("whole", info)
                self.assertNotIn("business_status", info)
                self.assertEqual(info["compiled_submission_sha256"], templates.digest(b"Submission.lean"))
                self.assertEqual(info["reference_sha256"], templates.digest(b"WholeReference.lean"))

    def test_road_bound_uses_the_printed_rows(self):
        chain = semantic32._chain("P0072")
        self.assertEqual(list(chain), ["Rows", "Repair"])
        source, _, names = semantic32._gate("P0072", chain["Repair"])
        self.assertIn(b"(WholeReference.model p).accepts d", source)
        self.assertIn(b"validTime d", source)
        self.assertIn("Audit72.rejected32", names)
        self.assertIsNone(self.check("P0072", audit([n for n in names if n != "Audit72.rejected32"])))

    def test_local_proofs_do_not_score(self):
        for pid in ("P0059", "P0439", "P0455", "P0475", "P0496", "P0516", "P0522", "P0528"):
            with self.subTest(pid=pid):
                info = self.check(pid)
                self.assertEqual(info["status"], "local-lemma")
                self.assertFalse(info["applies_to_submission"])
                self.assertFalse(info["certifies_manuscript"])

    def test_no_evidence_from_incomplete_or_ambiguous_checks(self):
        _, _, names = semantic32._gate("P0058", semantic32._chain("P0058")["Repair"])
        expected = audit(names)
        for bad in (
            "", expected + expected, expected.replace("propext", "Foreign.axiom"),
            expected + "sorryAx", expected + "declaration uses 'sorry'",
            ValueError("failed elaboration"), subprocess.TimeoutExpired("lean", 3),
        ):
            with self.subTest(error=bad):
                self.assertIsNone(self.check("P0058", bad))
        for i in range(len(names)):
            self.assertIsNone(self.check("P0058", audit(names[:i] + names[i+1:])))
        with patch.object(semantic32.proof_limits, "expired", side_effect=[False, True]):
            self.assertIsNone(self.check("P0058"))

    def test_does_not_apply_to_another_reference_or_missing_submission(self):
        (self.work / "Submission.olean").unlink()
        with patch.object(basis.rows, "run_lean") as run:
            for pid, interface in (
                ("P0058", FIXED), ("P0058", ("Other", FIXED[-1])),
                ("P0058", ("WholeReference", {"fixed": "Alternate p"})),
                ("P0058", None), ("P0001", FIXED),
            ):
                self.assertIsNone(semantic32.check_ready(pid, self.work, COMPILER, interface))
            run.assert_not_called()

