"""Conditional coverage requires binary coefficients and exactly one choice."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_onehot

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
BASE = """
open scoped BigOperators
namespace WholeReference
structure Instance (n : Nat) where
  available : Fin n → Fin n → Prop
  predecessor : Fin n → Fin n → Prop
  need : Fin n → Fin n → Fin n → Fin n → ℝ
structure Decision (n : Nat) where
  openSite : Fin n → Fin n → ℝ
  pick : Fin n → Fin n → ℝ
def model (n : Nat) : ModelJudge.Model (Instance n) (Decision n) ℝ where
  Raw := fun _ => Decision n
  accepts := fun d => True ∧ ∀ u i r, d.available u i ∧ d.predecessor r u →
    ∀ j, d.need u i r j = 0 ∨ d.need u i r j = 1
  feasible := fun d x =>
    (∀ r j, x.openSite r j = 0 ∨ x.openSite r j = 1) ∧
    (∀ u i, x.pick u i = 0 ∨ d.available u i ∧ x.pick u i = 1) ∧
    (∀ u, (∑ i, x.pick u i) = 1) ∧
    (∀ u r, d.predecessor r u → ∀ j, (∑ i, d.need u i r j * x.pick u i) ≤ x.openSite r j)
  observe := fun _ x => x
  value := fun _ x => (∑ u, ∑ j, x.openSite u j) + (∑ u, ∑ i, x.pick u i)
  sense := .min
end WholeReference
def gold := WholeReference.model
"""
CAND = """
def submitted (n : Nat) : ModelJudge.Model (WholeReference.Instance n) (WholeReference.Decision n) ℝ where
  Raw := fun _ => WholeReference.Decision n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ r j, x.openSite r j = 0 ∨ x.openSite r j = 1) ∧
    (∀ u i, x.pick u i = 0 ∨ x.pick u i = 1) ∧
    (∀ u i, ¬ d.available u i → x.pick u i = 0) ∧
    (∀ u, (∑ i, x.pick u i) = 1) ∧
    (∀ r j u i, d.predecessor r u ∧ d.available u i ∧ d.need u i r j = 1 →
      x.pick u i ≤ x.openSite r j)
  observe := fun _ x => x
  value := fun _ x => ∑ u, ((∑ j, x.openSite u j) + (∑ i, x.pick u i))
  sense := .min
"""


class OneHotSearchTests(unittest.TestCase):
    def test_safe_selection(self):
        model = {"feasible": CAND + "#exit"}
        self.assertTrue(solver_onehot.applicable(BASE, model))
        self.assertFalse(solver_onehot.applicable(BASE, {"feasible": "True"}))
        self.assertNotIn("#exit", solver_onehot.source(BASE, model))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_both_directions(self):
        compiler = kernel.basis.with_mathlib(LEAN)
        modules = (*solver_onehot.IMPORTS, "GraphTransfer", "PlanGraph", "Pilot")
        prefix = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        with tempfile.TemporaryDirectory() as tmp:
            core = kernel._core(LEAN, Path(tmp))
            for name, ref, sub, expected in [
                ("conditional product", BASE, CAND, "equivalent"),
                ("coefficient two", BASE.replace("d.need u i r j = 1", "d.need u i r j = 2"),
                 CAND, "unknown"),
                ("two choices", BASE.replace("u i) = 1", "u i) = 2"),
                 CAND.replace("u i) = 1", "u i) = 2"), "unknown"),
                ("wrong mask", BASE, CAND.replace("¬ d.available", "d.available"), "unknown"),
                ("wrong objective", BASE, CAND.replace(" + (∑ i", " - (∑ i"), "unknown"),
            ]:
                with self.subTest(name=name):
                    text = prefix + ref + sub + solver_onehot.source(ref, {})
                    self.assertEqual(kernel._proof_result(compiler, core, text), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
