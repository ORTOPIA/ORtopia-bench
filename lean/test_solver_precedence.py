"""Audited quotient guards, predecessor chains and masked square roots."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_precedence


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  count : Nat
  width : Nat
abbrev Input (p : Parameter) := Fin (p.count * p.width) → ℝ
private def rad (z : ℝ) : ℝ := by
  classical
  exact if h : ∃ y : ℝ, 0 ≤ y ∧ y*y = z then Classical.choose h else 0
def model (p : Parameter) : ModelJudge.Model (Input p) ℝ ℝ where
  Raw := fun _ => ℝ
  accepts := fun _ => 0 < p.width
  feasible := fun d x =>
    (∀ j : Fin p.count,
      (∑ r : Fin (p.count * p.width),
        if r.val / p.width = j.val ∧ j.val * p.width < r.val then d r else 0) ≤ x) ∧
    (∀ (j : Fin p.count) (i : Nat),
      (∑ r : Fin (p.count * p.width),
        if ∃ k : Nat, k ≤ i ∧ r.val / p.width + k * 2 = j.val then d r else 0) ≤ x)
  observe := fun _ x => x
  value := fun d x => ∑ j : Fin p.count, rad (∑ r : Fin (p.count * p.width),
    if r.val / p.width = j.val then d r else 0)
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan (_ : GParam) := ℝ
def gold (p : GParam) := WholeReference.model p
"""

_SUBMISSION = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) ℝ ℝ where
  Raw := fun _ => ℝ
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ (j : Fin p.count) (i : Nat),
      (∑ r : Fin (p.count * p.width),
        if ∃ a : Fin p.count, (∃ k : Nat, k ≤ i ∧ a.val + k * 2 = j.val) ∧
          a.val * p.width ≤ r.val ∧ r.val < (a.val + 1) * p.width then d r else 0) ≤ x) ∧
    (∀ j : Fin p.count,
      (∑ r : Fin (p.count * p.width),
        if (j.val * p.width ≤ r.val ∧ r.val < (j.val + 1) * p.width) ∧
          Fin.val r ≠ j.val * p.width then d r else 0) ≤ x)
  observe := fun _ x => x
  value := fun d x => ∑ j : Fin p.count, Real.sqrt (∑ r : Fin (p.count * p.width),
    if j.val * p.width ≤ r.val ∧ r.val < (j.val + 1) * p.width then d r else 0)
  sense := .min
"""


class SolverPrecedenceTest(unittest.TestCase):
    def test_select_only_positive_denominators(self):
        compiled = {"observe": "x", "feasible": _SUBMISSION + "\n#exit"}
        self.assertTrue(solver_precedence.applicable(_REFERENCE, compiled))
        self.assertNotIn("#exit", solver_precedence.source(_REFERENCE, compiled))
        missing = _REFERENCE.replace("0 < p.width", "True")
        self.assertFalse(solver_precedence.applicable(missing, compiled))
        self.assertFalse(solver_precedence.applicable(_REFERENCE, dict(compiled, observe="x.1")))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_transfers(self):
        modules = (*solver_precedence.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {name}\n" for name in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("half-open", _SUBMISSION, "equivalent"),
            ("includes endpoint", _SUBMISSION.replace("r.val < (a.val", "r.val ≤ (a.val"), "unknown"),
            ("only first entry", _SUBMISSION.replace("Fin.val r ≠", "Fin.val r ="), "unknown"),
            ("wrong objective", _SUBMISSION.replace("fun d x => ∑ j", "fun d x => 1 + ∑ j"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for label, sub, status in cases:
                with self.subTest(label=label):
                    body = solver_precedence.source(_REFERENCE, {"observe": "x", "feasible": sub})
                    result = kernel._proof_result(compiler, core, header + _REFERENCE + sub + body)
                    self.assertEqual(result, (status, None, None))


if __name__ == "__main__":
    unittest.main()
