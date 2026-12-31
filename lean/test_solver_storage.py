"""Check Storage graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_storage as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "Fin.succ Fin.castSucc Option.elim", "value": "∑"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i, x.charge i ≥ 0 ∧ x.generate i ≥ 0) ∧
    (∀ i, ¬ (x.chargeMode i = true ∧ x.generationMode i = true)) ∧
    (∀ i, d.minP * (if x.chargeMode i then 1 else 0) ≤ x.charge i ∧
        x.charge i ≤ d.maxP * (if x.chargeMode i then 1 else 0)) ∧
    (∀ i, d.minG * (if x.generationMode i then 1 else 0) ≤ x.generate i ∧
        x.generate i ≤ d.maxG * (if x.generationMode i then 1 else 0)) ∧
    (∀ i : Fin p, x.energy i.succ = x.energy i.castSucc +
        d.chargeFactor*x.charge i - d.generationFactor*x.generate i) ∧
    (∀ i : Fin p, x.energy i.castSucc + d.chargeFactor*x.charge i ≤ d.high) ∧
    (∀ i : Fin p, x.energy i.castSucc - d.generationFactor*x.generate i ≥ d.low) ∧
    (d.low ≤ x.energy 0 ∧ x.energy 0 ≤ d.high) ∧
    d.target.elim True (fun v => x.energy 0 + d.chargeFactor * (∑ i, x.charge i) -
      d.generationFactor * (∑ i, x.generate i) = v)
  observe := fun _ x => x
  value := fun d x => ∑ i, (d.revenue i * x.generate i - d.fee i * x.charge i)
  sense := .max
"""


class StorageTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/07_energy_infrastructure"
                  / "Storage-Charging-And-Generation-Scheduling_OR(UTD-24)_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0062", LEAN, folder, core)
            for label, sub, expected in (
                    ("prefix and mode", _SUB, "equivalent"),
                    ("stale energy", _SUB.replace("i.succ =", "i.castSucc ="), "unknown"),
                    ("fee sign", _SUB.replace("- d.fee", "+ d.fee"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
