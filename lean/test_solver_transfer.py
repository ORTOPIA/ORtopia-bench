"""Kernel regressions for bidirectional plan transfers."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_transfer


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
namespace WholeReference
def profit (d x : ℝ) := x + d + x
def model (p : Unit) : ModelJudge.Model ℝ ℝ ℝ where
  Raw := fun _ => ℝ
  accepts := fun d => 0 ≤ d
  feasible := fun d x => (0 ≤ x ∧ x ≤ d) ∧ x ≤ d + 1
  observe := fun d x => x
  value := fun d x => profit d x
  sense := .min
end WholeReference
def gold (p : Unit) : ModelJudge.Model ℝ ℝ ℝ := WholeReference.model p
"""

_SUBMISSION = """
def submitted (p : Unit) : ModelJudge.Model ℝ ℝ ℝ where
  Raw := fun _ => ℝ
  accepts := fun _ => True
  feasible := fun d x => x ≤ d ∧ (0 ≤ x ∧ x ≤ 2*d) ∧ 0 ≤ x
  observe := fun d x => x
  value := fun d x => 2*x+d
  sense := .min
"""

_INDICATORS = """
open scoped BigOperators
namespace WholeReference
def model (n : ℕ) : ModelJudge.Model ℕ (Fin n → Bool) ℝ where
  Raw := fun _ => Fin n → Bool
  accepts := fun _ => True
  feasible := fun d x => (∑ i, if x i then (1 : ℕ) else 0) ≤ min d n
  observe := fun d x => x
  value := fun d x => ∑ i, if x i then (d : ℝ) else 0
  sense := .max
end WholeReference
def gold (n : ℕ) := WholeReference.model n
def submitted (n : ℕ) : ModelJudge.Model ℕ (Fin n → Bool) ℝ where
  Raw := fun _ => Fin n → Bool
  accepts := fun _ => True
  feasible := fun d x => (∑ i, if x i then (1 : ℕ) else 0) ≤ d
  observe := fun d x => x
  value := fun d x => ∑ i, (d : ℝ) * (if x i then 1 else 0)
  sense := .max
"""


class SolverTransferTest(unittest.TestCase):
    def test_declarations_from_pinned_reference_only(self):
        self.assertEqual(solver_transfer.helpers(_REFERENCE), ("WholeReference.profit",))
        with self.assertRaises(ValueError):
            solver_transfer.source(["WholeReference.model"], ("profit]\n#exit",), {})

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_transfers(self):
        header = "".join(f"import {m}\n" for m in (*solver_transfer.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot"))
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("duplicate and implied bounds", _REFERENCE, _SUBMISSION, "equivalent"),
            ("indicator cardinality", _INDICATORS, "", "equivalent"),
            ("missing boundary", _REFERENCE, _SUBMISSION.replace("x ≤ d", "x < d"), "unknown"),
            ("extra plans", _REFERENCE, _SUBMISSION.replace("x ≤ d", "x ≤ d+1"), "unknown"),
            ("wrong objective", _REFERENCE, _SUBMISSION.replace("2*x+d", "2*x+d+1"), "unknown"),
            ("wrong observation", _REFERENCE, _SUBMISSION.replace("x => x\n", "x => x+1\n"), "unknown"),
            ("wrong sense", _REFERENCE, _SUBMISSION.replace(".min", ".max"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, status in cases:
                with self.subTest(name=name):
                    body = solver_transfer.source(["WholeReference.model"], solver_transfer.helpers(ref), {})
                    result = kernel._proof_result(compiler, core, header + kernel.OPTIONS + ref + sub + body)
                    self.assertEqual(result, (status, None, None))


if __name__ == "__main__":
    unittest.main()
