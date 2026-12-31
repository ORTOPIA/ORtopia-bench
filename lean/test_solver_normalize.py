"""Regression tests for aggregate indicator bounds and guarded input facts."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_normalize


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
private def flag (b : Bool) : ℝ := if b then 1 else 0
private def allowed {n : ℕ} (d : Bool × Bool) (x : Bool × (Fin n → Bool)) := x.1 = d.1
def model (n : ℕ) : ModelJudge.Model (Bool × Bool) (Bool × (Fin n → Bool)) ℝ where
  Raw := fun _ => Bool × (Fin n → Bool)
  accepts := fun d => (∀ x : Bool × (Fin n → Bool), allowed d x → x.1 = d.2) ∧ True
  feasible := fun d x =>
    ((n : ℝ) * flag x.1 ≤ ∑ i, flag (x.2 i)) ∧ allowed d x
  observe := fun _ x => x
  value := fun d x => -(flag d.1) + flag x.1
  sense := .min
end WholeReference
def gold (n : ℕ) := WholeReference.model n
"""

_SUBMISSION = """
def submitted (n : ℕ) : ModelJudge.Model (Bool × Bool) (Bool × (Fin n → Bool)) ℝ where
  Raw := fun _ => Bool × (Fin n → Bool)
  accepts := fun _ => False
  feasible := fun d x =>
    x.1 = d.2 ∧ (∀ i, (if x.2 i then (1 : ℝ) else 0) ≥ (if x.1 then (1 : ℝ) else 0)) ∧ x.1 = d.1
  observe := fun _ x => x
  value := fun d x => (if x.1 then 1 else 0) - (if d.1 then 1 else 0)
  sense := .min
"""


_ROWS = """
open scoped BigOperators
namespace WholeReference
def model (n : ℕ) : ModelJudge.Model ℝ (Fin n → Bool × ℝ × ℝ) ℝ where
  Raw := fun _ => Fin n → Bool × ℝ × ℝ
  accepts := fun _ => True
  feasible := fun d x => ∀ i,
    (x i).2.1 ≤ (x i).2.2 + d * (1 - (if (x i).1 then 1 else 0)) ∧
    (x i).2.2 ≤ d * (if (x i).1 then 1 else 0)
  observe := fun _ x => x
  value := fun _ x => ∑ i, (x i).2.1
  sense := .min
end WholeReference
def gold (n : ℕ) := WholeReference.model n
"""

_EXTRA_BOUND = """
def submitted (n : ℕ) : ModelJudge.Model ℝ (Fin n → Bool × ℝ × ℝ) ℝ where
  Raw := fun _ => Fin n → Bool × ℝ × ℝ
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i, (x i).2.2 ≤ d * (if (x i).1 then 1 else 0)) ∧
    (∀ i, (x i).2.1 ≤ (x i).2.2 + d * (1 - (if (x i).1 then 1 else 0))) ∧
    (∀ i, (x i).2.1 ≤ d)
  observe := fun _ x => x
  value := fun _ x => ∑ i, (x i).2.1
  sense := .min
"""


class SolverNormalizeTest(unittest.TestCase):
    def test_detection_never_inserts_candidate_text(self):
        compiled = {"feasible": _SUBMISSION + "\n#exit"}
        self.assertTrue(solver_normalize.applicable(_REFERENCE, compiled))
        self.assertFalse(solver_normalize.applicable("", compiled))
        self.assertFalse(solver_normalize.applicable(_REFERENCE, {"feasible": "True"}))
        self.assertNotIn("#exit", solver_normalize.source(_REFERENCE, compiled))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_bounds(self):
        modules = (*solver_normalize.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {module}\n" for module in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("indexed redundant bound", _ROWS, _EXTRA_BOUND, "equivalent"),
            ("strict bound", _ROWS, _EXTRA_BOUND.replace("≤ d)", "< d)"), "unknown"),
            ("all cardinalities", _REFERENCE, _SUBMISSION, "equivalent"),
            ("no input fact", _REFERENCE.replace("x.1 = d.2", "True"), _SUBMISSION, "unknown"),
            ("wrong direction", _REFERENCE, _SUBMISSION.replace("≥", "≤"), "unknown"),
            ("wrong objective", _REFERENCE, _SUBMISSION.replace(" - (if d", " + (if d"), "unknown"),
            ("wrong sense", _REFERENCE, _SUBMISSION.replace(".min", ".max"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, status in cases:
                with self.subTest(name=name):
                    body = solver_normalize.source(ref, {"feasible": sub})
                    result = kernel._proof_result(compiler, core, header + ref + sub + body)
                    self.assertEqual(result, (status, None, None))


if __name__ == "__main__":
    unittest.main()
