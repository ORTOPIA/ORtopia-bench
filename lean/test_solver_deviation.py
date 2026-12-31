"""Check a finite equilibrium using full and reduced deviation plans."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_deviation


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
abbrev Array2 (n : ℕ) := Fin n → Fin n → ℝ
structure Plan (n : ℕ) where
  bid : Array2 n
  response : Array2 n
  rate : ℝ
def gap {n : ℕ} (a : Array2 n) (x : Plan n) (j g : Fin n) : ℝ :=
  x.rate - a j g + ∑ r, ∑ h, (if r = j then 2 else 1) * a r h * x.response r h
def valid {n : ℕ} (a : Array2 n) (x : Plan n) : Prop :=
  (∀ i g, 0 ≤ x.bid i g) ∧
  (∀ g, (∑ i, x.bid i g) = ∑ j, x.response j g) ∧
  ∀ j g, 0 ≤ gap a x j g ∧ 0 ≤ x.response j g ∧ x.response j g * gap a x j g = 0
def payoff {n : ℕ} (x : Plan n) (i : Fin n) := x.rate * ∑ g, x.bid i g
def model (n : ℕ) : ModelJudge.Model (Array2 n) (Plan n) (Fin n → ℝ) where
  Raw := fun _ => Plan n
  accepts := fun _ => True
  feasible := fun a x => valid a x ∧ ∀ i y, valid a y →
    (∀ k, k ≠ i → ∀ g, x.bid k g = y.bid k g) → payoff y i ≤ payoff x i
  observe := fun _ x => x
  value := fun _ x => payoff x
  sense := .max
end WholeReference
def gold (n : ℕ) := WholeReference.model n
"""

_REDUCED = """
def expandedGap {n : ℕ} (a b : WholeReference.Array2 n) (c : ℝ) (j g : Fin n) : ℝ :=
  c - a j g + ((∑ r, ∑ h, a r h * b r h) + ∑ h, a j h * b j h)
def submitted (n : ℕ) : ModelJudge.Model (WholeReference.Array2 n) (WholeReference.Plan n) (Fin n → ℝ) where
  Raw := fun _ => WholeReference.Plan n
  accepts := fun _ => True
  feasible := fun a x =>
    (∀ i g, 0 ≤ x.bid i g) ∧
    (∀ j g, 0 ≤ x.response j g) ∧
    (∀ g, (∑ i, x.bid i g) = ∑ j, x.response j g) ∧
    (∀ j g, 0 ≤ expandedGap a x.response x.rate j g) ∧
    (∀ j g, x.response j g * expandedGap a x.response x.rate j g = 0) ∧
    ∀ i (z : Fin n → ℝ) (u : WholeReference.Array2 n) (v : ℝ),
      ((∀ g, 0 ≤ z g) ∧
       (∀ j g, 0 ≤ u j g) ∧
       (∀ g, z g + ((∑ k, x.bid k g) - x.bid i g) = ∑ j, u j g) ∧
       (∀ j g, 0 ≤ expandedGap a u v j g) ∧
       (∀ j g, u j g * expandedGap a u v j g = 0)) →
      x.rate * (∑ g, x.bid i g) ≥ v * (∑ g, z g)
  observe := fun _ x => x
  value := fun _ x i => x.rate * (∑ g, x.bid i g)
  sense := .max
"""


class SolverDeviationTest(unittest.TestCase):
    def test_selection_is_not_a_verdict(self):
        compiled = {"feasible": _REDUCED + "\n#exit"}
        self.assertTrue(solver_deviation.applicable(_REFERENCE, compiled))
        self.assertFalse(solver_deviation.applicable(_REFERENCE, {"feasible": "True"}))
        self.assertNotIn("#exit", solver_deviation.source(_REFERENCE, compiled))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_deviations(self):
        modules = (*solver_deviation.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("same deviation", _REDUCED, "equivalent"),
            ("wrong diagonal", _REDUCED.replace("+ ∑ h, a j h", "- ∑ h, a j h"), "unknown"),
            ("old row retained", _REDUCED.replace(" - x.bid i g", ""), "unknown"),
            ("wrong comparison", _REDUCED.replace("≥ v *", "≤ v *"), "unknown"),
            ("wrong objective", _REDUCED.replace("fun _ x i => x.rate", "fun _ x i => 2 * x.rate"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, sub, status in cases:
                with self.subTest(name=name):
                    body = solver_deviation.source(_REFERENCE, {"feasible": sub})
                    result = kernel._proof_result(compiler, core, header + _REFERENCE + sub + body)
                    self.assertEqual(result, (status, None, None))


if __name__ == "__main__":
    unittest.main()
