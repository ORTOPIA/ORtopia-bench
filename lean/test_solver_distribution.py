"""Regression checks for budgets on time-zero events."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_distribution as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "∀ w, ∫ t, f t"}
_ALIASES = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
"""
_PAYMENTS = """
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ w, 0 ≤ x.price w) ∧ 0 ≤ x.multiplier ∧
    (∀ v w, (∀ s, 0 ≤ s ∧ s ≤ d.procurement → d.market s v = d.market s w) → x.price v = x.price w) ∧
    ((∫ w, x.price w * max 0 ((d.forecast d.procurement w - x.price w*(1+x.multiplier))/(2*d.slope))
      ∂d.law) ≤ d.budget)
  observe := fun _ x => x
  value := (model p).value
  sense := .max
"""


class DistributionTest(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_conditional_budget(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/08_finance_business"
                  / "Supply-Contract-Pricing-And-Financial-Hedging_OR(UTD-24)_2009")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        proof = strategy.source(ref, dict(_HINT, feasible=_HINT["feasible"] + "\n#exit"))
        self.assertNotIn("#exit", proof)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0455", LEAN, folder, core)
            for name, sub, expected in (
                ("aggregate only", _PAYMENTS, "different"),
                ("conditional restored", "def submitted := WholeReference.model\n", "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    src = solver_search._header(header + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
