"""Check the complete typed arrival obligation and the rejection of partial audits."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from unified import arrival31
from whole import basis


class ArrivalProofTests(unittest.TestCase):
    def test_single_compilation_unit_has_no_assumed_first_sale_law(self):
        code = arrival31.source()
        self.assertIn("theorem firstHit", code)
        self.assertIn("theorem complete (p : GParam) :", code)
        self.assertIn("PlanGraph.Equivalent (WholeReference.model p) (submitted p)", code)
        self.assertIn("firstHit a hr (Gamma.side s)", code)
        self.assertNotRegex(code, r"(?m)^\s*(axiom|sorry|admit)\b")
        self.assertNotRegex(code, r"(?m)^import (?!Mathlib|PlanGraph|Submission)")
        self.assertEqual(code.count("#print axioms Live491.complete"), 1)

    def test_partial_proof_or_foreign_axiom_never_scores(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for mod in ("Submission", "WholeReference"):
                (work / f"{mod}.lean").write_text(mod, encoding="utf8")
            compiler = basis.rows.LeanWithImports("lean", ())
            interface = ("WholeReference", {"fixed": "WholeReference.model p"})
            run = arrival31.check_ready
            audit = "".join(
                f"'{n}' depends on axioms: [propext]\n" for n in arrival31.TARGETS[:-1]
            )
            for suffix in ("", "'Live491.complete' depends on axioms: [sorryAx]\n"):
                with patch.object(basis.rows, "run_lean", return_value=audit + suffix):
                    self.assertIsNone(run("P0491", work, compiler, interface))
            with patch.object(basis.rows, "run_lean") as lean:
                self.assertIsNone(run("P0491", work, compiler, ("WholeReference", {"fixed": "other"})))
                lean.assert_not_called()
