"""Partial proofs are diagnostic evidence, never a full graph decision."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from whole import general_kernel as kernel, solver_sections


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

MODEL = """
namespace WholeReference
abbrev Plan (_p : Nat) := Nat
def model (p : Nat) : ModelJudge.Model Nat (Plan p) Nat where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => (d ≤ x) ∧ (x ≤ p)
  observe := fun _ x => x
  value := fun d x => x + d
  sense := .min
end WholeReference
abbrev GInput (_p : Nat) := Nat
abbrev GPlan := WholeReference.Plan
def gold := WholeReference.model
def submitted (p : Nat) : ModelJudge.Model Nat (GPlan p) Nat where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x => (x ≤ p) ∧ (d ≤ x)
  observe := fun _ x => x
  value := fun d x => d + x
  sense := .min
"""


class SectionTests(unittest.TestCase):
    def test_partial_or_unaudited_results_never_decide(self):
        log = "".join(f"'{name}' does not depend on any axioms\n"
                      for name in (*solver_sections.PARTS, "finding"))
        body = solver_sections.source("", {})
        for output in (log + "true\nfalse\ntrue\nPilot.Status.equivalent\n",
                       log + "true\ntrue\nPilot.Status.unknown\n",
                       log.replace("'sameValue' does not depend on any axioms",
                                   "'sameValue' depends on axioms: [sorryAx]") +
                       "true\ntrue\ntrue\nPilot.Status.equivalent\n"):
            with patch.object(kernel.basis.rows, "run_lean", return_value=output):
                status, detail, issue = kernel._proof_result(None, None, body)
                self.assertEqual((status, detail), ("unknown", None))
                self.assertTrue(issue.startswith("certificate-audit-error:"))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_independent_implications_and_cost(self):
        compiler = kernel.basis.with_mathlib(LEAN)
        imports = (*solver_sections.IMPORTS, "GraphTransfer", "PlanGraph", "Pilot")
        header = "".join(f"import {m}\n" for m in imports) + kernel.OPTIONS
        self.assertTrue(solver_sections.applicable(MODEL, {"feasible": "a ∧ b"}))
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, verdict, parts in (
                ("reordered", MODEL, "equivalent", [True, True, True]),
                ("missing row", MODEL.replace("(x ≤ p) ∧ (d ≤ x)", "(x ≤ p)"),
                 "unknown", [True, False, True]),
                ("wrong cost", MODEL.replace("=> d + x", "=> d + x + 1"),
                 "unknown", [True, True, False]),
                ("wrong sense", MODEL.replace(".min", ".max", 1), "unknown", [True, True, True]),
            ):
                with self.subTest(name=name):
                    src = header + ref + solver_sections.source(ref, {})
                    self.assertEqual(kernel._proof_result(compiler, core, src),
                                     (verdict, dict(zip(solver_sections.PARTS, parts)), None))


if __name__ == "__main__":
    unittest.main()
