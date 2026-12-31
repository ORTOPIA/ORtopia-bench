"""Removing eligibility tests needs an independent zero constraint."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_maskcost


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REF = """
open scoped BigOperators
namespace WholeReference
structure Input (n : ℕ) where
  active : Fin n → Bool
  price : Fin n → ℝ
  lim : ℝ
structure Plan (n : ℕ) where
  take : Fin n → ℝ
def model (n : ℕ) : ModelJudge.Model (Input n) (Plan n) ℝ where
  Raw := fun _ => Plan n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i, (x.take i = 0 ∨ x.take i = 1) ∧ (d.active i = false → x.take i = 0)) ∧
    (∑ i, if d.active i then d.price i * x.take i else 0) ≤ d.lim ∧
    (∀ i j, d.active i = true →
      ((d.active j = true → x.take i ≤ x.take j) ∧ (d.price j = 0 → x.take i ≤ x.take j)))
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
def gold := WholeReference.model
"""

_SUB = """
def submitted (n : ℕ) : ModelJudge.Model (WholeReference.Input n) (WholeReference.Plan n) ℝ where
  Raw := fun _ => WholeReference.Plan n
  accepts := fun _ => True
  feasible := fun d x =>
    (∑ i, d.price i * x.take i) ≤ d.lim ∧
    (∀ i, d.active i = true → x.take i = 0 ∨ x.take i = 1) ∧
    (∀ i, d.active i = false → x.take i = 0) ∧
    (∀ j i, d.active i = true ∧ (d.active j = true ∨ d.price j = 0) → x.take i ≤ x.take j)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class MaskCostTest(unittest.TestCase):
    def test_detection(self):
        self.assertTrue(solver_maskcost.applicable(_REF, {"feasible": _SUB}))
        self.assertFalse(solver_maskcost.applicable(_REF.replace("false", "true"), {"feasible": _SUB}))
        self.assertNotIn("#exit", solver_maskcost.source(_REF, {"feasible": "#exit"}))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_unmask_requires_both_directions(self):
        imports = (*solver_maskcost.IMPORTS, "GraphTransfer", "PlanGraph", "Pilot")
        header = "".join(f"import {m}\n" for m in imports) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for sub, status in (
                (_SUB, "equivalent"),
                (_SUB.replace("false → x.take i = 0", "false → x.take i = 1"), "unknown"),
                (_SUB.replace("d.price j = 0", "d.price j = 1"), "unknown"),
                (_SUB.replace("≤ d.lim", "< d.lim"), "unknown"),
            ):
                with self.subTest(sub=sub):
                    src = header + _REF + sub + solver_maskcost.source(_REF, {"feasible": sub})
                    self.assertEqual(kernel._proof_result(compiler, core, src), (status, None, None))


if __name__ == "__main__":
    unittest.main()
