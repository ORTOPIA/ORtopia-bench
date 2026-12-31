"""Check GaussianMenu graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_gaussian_menu as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": ".commission .priorVariance .mean Real.exp Real.sqrt Integrable"}
_SUB = """
open WholeReference MeasureTheory
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Menu × (ℝ → ℝ → ℝ) × (ℝ → ℝ)
  accepts := fun _ => True
  feasible := fun d x =>
    let y := x.1
    let f := x.2.1
    let diffuse := fun s : ℝ => 0 < s ∧ s ≤ 1 ∧ 0 < d.priorVariance * (1-s^2)
    (∀ a, 0 ≤ y.commission a) ∧
    (∀ a b, sellerPay y a b ≤ sellerPay y a a) ∧
    (∀ s, diffuse s →
      let sd := Real.sqrt (d.priorVariance*(1-s^2))
      ∀ a, f s a = (1 / sd) * (Real.exp (- (((a-d.mean)/sd)^2/2)) / Real.sqrt (2*Real.pi))) ∧
    (∀ s, diffuse s →
      Integrable (fun a => sellerPay y a a * f s a) volume ∧
      Integrable (fun a => y.commission a * f s a) volume ∧
      Integrable (fun a => (a + y.commission a) * f s a) volume ∧
      Integrable (fun a => y.commission a ^ 2 * f s a) volume) ∧
    (∀ s ∈ domain, x.2.2 s = payoff d y s)
  observe := fun _ x => x.1
  value := fun _ x => x.2.2 1
  sense := .max
"""


class GaussianMenuTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/08_finance_business"
                  / "Information-Acquisition-And-Forecast-Based-Contracts_MS(UTD-24)_2016")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0472", LEAN, folder, core)
            for label, sub, expected in (
                    ("all variances", _SUB, "different"),
                    ("only linear", _SUB.replace("commission a ^ 2", "commission a"), "unknown"),
                    ("restricted tests", _SUB.replace("0 < s ∧", "3/4 < s ∧"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
