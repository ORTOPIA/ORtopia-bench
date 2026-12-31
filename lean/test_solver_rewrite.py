"""Regression tests for finite sum normalization and derived zero bounds."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_rewrite


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_LINEAR = """
open scoped BigOperators
namespace WholeReference
def bit (b : Bool) : ℝ := if b then 1 else 0
def model (n : ℕ) : ModelJudge.Model (Bool × ℝ) (Fin n → Bool × ℝ) ℝ where
  Raw := fun _ => Fin n → Bool × ℝ
  accepts := fun _ => True
  feasible := fun d x => ∀ i, bit (x i).1 ≤ bit d.1 ∧
    0 ≤ (x i).2 + d.2 ∧ (x i).2 - d.2 ≤ 0
  observe := fun _ x => x
  value := fun d x => ∑ i, (0 - d.2) * (x i).2
  sense := .max
end WholeReference
def gold (n : ℕ) := WholeReference.model n
"""

_ABS = """
def submitted (n : ℕ) : ModelJudge.Model (Bool × ℝ) (Fin n → Bool × ℝ) ℝ where
  Raw := fun _ => Fin n → Bool × ℝ
  accepts := fun _ => True
  feasible := fun d x => (∀ i, abs (x i).2 ≤ d.2) ∧ (∀ i, (x i).1 = true → d.1 = true)
  observe := fun _ x => x
  value := fun d x => 0 - (∑ i, d.2 * (x i).2)
  sense := .max
"""

_GROUP = """
open scoped BigOperators
namespace WholeReference
abbrev Input (n : ℕ) := (Fin n → Bool) × (Fin n → Fin n → ℝ)
abbrev Plan (n : ℕ) := Fin n → Fin n → Fin n → ℝ
def model (n : ℕ) : ModelJudge.Model (Input n) (Plan n) ℝ where
  Raw := fun _ => Plan n
  accepts := fun d => ∀ i k, 0 ≤ d.2 i k
  feasible := fun d x => (∀ m i k, 0 ≤ x m i k) ∧ (∀ i k, (∑ m, x m i k) ≤ d.2 i k)
  observe := fun _ x => x
  value := fun d x => ∑ i, if d.1 i then ∑ m, ∑ k, x m i k else 0
  sense := .min
end WholeReference
def gold (n : ℕ) := WholeReference.model n
"""

_GROUP_ROWS = """
def submitted (n : ℕ) : ModelJudge.Model (WholeReference.Input n) (WholeReference.Plan n) ℝ where
  Raw := fun _ => WholeReference.Plan n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i k, (∑ m, x m i k) ≤ d.2 i k) ∧ (∀ m i k, 0 ≤ x m i k) ∧
    ∀ g, (∑ i, ∑ k, if d.1 i = g then d.2 i k else 0) = 0 →
      ∀ m k i, d.1 i = g → x m i k = 0
  observe := fun _ x => x
  value := fun d x => ∑ m, ∑ i, ∑ k, if d.1 i then x m i k else 0
  sense := .min
"""


class SolverRewriteTest(unittest.TestCase):
    def test_detection_only(self):
        self.assertTrue(solver_rewrite.applicable(_LINEAR, {"feasible": _ABS}))
        self.assertTrue(solver_rewrite.applicable(_GROUP, {"feasible": _GROUP_ROWS, "value": _GROUP_ROWS}))
        self.assertFalse(solver_rewrite.applicable(_GROUP, {"feasible": "True", "value": "1"}))
        self.assertNotIn("#exit", solver_rewrite.source(_LINEAR, {"feasible": "#exit"}))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_transfers(self):
        modules = (*solver_rewrite.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("absolute bounds and negative sum", _LINEAR, _ABS, "equivalent"),
            ("strict bound", _LINEAR, _ABS.replace("≤ d.2", "< d.2"), "unknown"),
            ("wrong implication", _LINEAR, _ABS.replace("→ d.1 = true", "→ d.1 = false"), "unknown"),
            ("wrong sign", _LINEAR, _ABS.replace("0 - (∑", "0 + (∑"), "unknown"),
            ("zero group", _GROUP, _GROUP_ROWS, "equivalent"),
            ("wrong group", _GROUP, _GROUP_ROWS.replace("= g → x", "≠ g → x"), "unknown"),
            ("wrong objective", _GROUP, _GROUP_ROWS.replace("then x m i k", "then 2 * x m i k"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, status in cases:
                with self.subTest(name=name):
                    body = solver_rewrite.source(ref, {"feasible": sub})
                    result = kernel._proof_result(compiler, core, header + ref + sub + body)
                    self.assertEqual(result, (status, None, None))


if __name__ == "__main__":
    unittest.main()
