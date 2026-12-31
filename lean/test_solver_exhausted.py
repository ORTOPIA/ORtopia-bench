"""Check Exhausted graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_exhausted as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": ".rate .inventory .horizon .demand .inverse Nat.pred"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × (Nat → ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)
  accepts := fun _ => True
  feasible := fun d x =>
    let V := x.2.1
    let R := x.2.2.1
    let opt := x.2.2.2
    let payoff := fun a l => (if l = 0 then 0 else l*d.inverse l) - l*a
    (∀ a, 0 ≤ a → 0 ≤ opt a ∧ opt a ≤ d.demand 0) ∧
    (∀ a, 0 ≤ a → R a = payoff a (opt a)) ∧
    (∀ a l, 0 ≤ a ∧ 0 ≤ l ∧ l ≤ d.demand 0 → payoff a l ≤ R a) ∧
    (∀ a l, 0 ≤ a ∧ 0 ≤ l ∧ l ≤ d.demand 0 ∧ R a = payoff a l → opt a ≤ l) ∧
    (∀ n t, n ≤ p.inventory ∧ 0 ≤ t ∧ t ≤ d.horizon → 0 ≤ V n t ∧ (n=0 ∨ t=0 → V n t = 0)) ∧
    (∀ n t, 0 < n ∧ n ≤ p.inventory ∧ 0 ≤ t ∧ t ≤ d.horizon → 0 ≤ V n t - V n.pred t) ∧
    (∀ n t, 0 < n ∧ n ≤ p.inventory ∧ 0 ≤ t ∧ t ≤ d.horizon → V n t = R (V n t - V n.pred t)) ∧
    (∀ n, n ≤ p.inventory → ∀ t, 0 ≤ t ∧ t ≤ d.horizon →
      ∀ e : ℝ, 0 < e → ∃ b : ℝ, 0 < b ∧ ∀ s, 0 ≤ s ∧ s ≤ d.horizon ∧ |s-t| < b → |V n s - V n t| < e) ∧
    (∀ k (h : Fin k → ℝ) z, k ≤ p.inventory ∧ 0 ≤ z ∧ z ≤ d.horizon →
      x.1.rate k h z (d.horizon-z) = if p.inventory-k = 0 then 0 else opt z)
  observe := fun _ x => x.1
  value := fun d x => x.2.1 p.inventory d.horizon
  sense := .max
"""


class ExhaustedTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/08_finance_business"
                  / "Deadline-Constrained-Dynamic-Inventory-Pricing_MS(UTD-24)_1994")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0445", LEAN, folder, core)
            for label, sub, expected in (
                    ("diagonal", _SUB, "different"),
                    ("calendar", _SUB.replace("z (d.horizon-z)", "z z"), "unknown"),
                    ("changed capacity", _SUB.replace("opt a ≤ d.demand 0", "opt a ≤ 0"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
