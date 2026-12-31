"""Check masked assignments and pairwise order constraints in Lean."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_rows


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
structure Input (n : Nat) where
  allowed : Fin n → Bool → Bool
structure Plan (n : Nat) where
  choose : Fin n → Bool → Bool
  edge : Fin n → Fin n → Bool → Bool
  prior : Fin n → Fin n → Bool
private def indicator (b : Bool) : ℝ := if b then 1 else 0
private def linked (u v a b g : Bool) : Prop :=
  indicator u ≤ indicator g ∧ indicator u + indicator v ≤ indicator a ∧
  indicator u + indicator v ≤ indicator b ∧
  indicator a + indicator b - 1 ≤ indicator u + indicator v
def model (n : Nat) : ModelJudge.Model (Input n) (Plan n) ℝ where
  Raw := fun _ => Plan n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i a, indicator (x.choose i a) ≤ indicator (d.allowed i a)) ∧
    (∀ i, (∑ a, indicator (x.choose i a)) = 1) ∧
    (∀ i j a, linked (x.edge i j a) (x.edge j i a) (x.choose i a) (x.choose j a) (x.prior i j)
      ∨ (i = j ∧ x.edge i j a = false))
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
def gold (n : Nat) := WholeReference.model n
"""

_SUBMISSION = """
def submitted (n : Nat) : ModelJudge.Model (WholeReference.Input n) (WholeReference.Plan n) ℝ where
  Raw := fun _ => WholeReference.Plan n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i, (∑ a, if d.allowed i a then (if x.choose i a then (1 : ℝ) else 0) else 0) = 1) ∧
    (∀ i a, x.choose i a = true → d.allowed i a = true) ∧
    (∀ i j a, x.edge i j a = true → (i ≠ j ∧ d.allowed i a = true) ∧ d.allowed j a = true) ∧
    (∀ i j a, i ≠ j → d.allowed i a = true → d.allowed j a = true →
      let ab := if x.edge i j a then (1 : ℝ) else 0
      let ba := if x.edge j i a then (1 : ℝ) else 0
      let u := if x.choose i a then (1 : ℝ) else 0
      let v := if x.choose j a then (1 : ℝ) else 0
      ab ≤ (if x.prior i j then 1 else 0) ∧ ab + ba ≤ u ∧ ab + ba ≤ v ∧ u + v - 1 ≤ ab + ba)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class SolverRowsTest(unittest.TestCase):
    def test_uses_only_reference_field_names(self):
        compiled = {"feasible": _SUBMISSION + "\n#exit"}
        self.assertTrue(solver_rows.applicable(_REFERENCE, compiled))
        self.assertFalse(solver_rows.applicable(_REFERENCE, {"feasible": "True"}))
        self.assertFalse(solver_rows.applicable("", compiled))
        self.assertNotIn("#exit", solver_rows.source(_REFERENCE, compiled))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_checked_rows(self):
        modules = (*solver_rows.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("same assignments and orders", _SUBMISSION, "equivalent"),
            ("missing eligibility", _SUBMISSION.replace(
                "(∀ i a, x.choose i a = true → d.allowed i a = true) ∧", ""), "unknown"),
            ("permits diagonal", _SUBMISSION.replace("(i ≠ j ∧ d.allowed", "(True ∧ d.allowed"), "unknown"),
            ("missing lower bound", _SUBMISSION.replace("u + v - 1 ≤", "u + v - 2 ≤"), "unknown"),
            ("different reported value", _SUBMISSION.replace("=> 0\n  sense", "=> 1\n  sense"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, sub, status in cases:
                with self.subTest(name=name):
                    body = solver_rows.source(_REFERENCE, {"feasible": sub})
                    result = kernel._proof_result(compiler, core, header + _REFERENCE + sub + body)
                    self.assertEqual(result, (status, None, None))


if __name__ == "__main__":
    unittest.main()
