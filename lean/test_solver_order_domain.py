"""Check OrderDomain graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_order_domain as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".truckOrder .droneOrder .roadArc .launch .land Sum.inl Sum.inr"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ k i, (x k).truckOrder (.inl i) ≤ p.roadInterior + 2) ∧
    (∀ k u i, (x k).droneOrder u i ≤ p.roadInterior + 2 + p.customers) ∧
    (∀ k i j, (x k).truck i j = true → d.roadArc i j = true) ∧
    (∀ k u i j, (x k).drone u (.inl i) (.inr j) = true → d.launch i j = true) ∧
    (∀ k u i j, (x k).drone u (.inr i) (.inl j) = true → d.land i j = true)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class OrderDomainTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/06_unmanned_aerial_vehicles"
                  / "Truck-Supported-Drone-Delivery-Scheduling_TRE_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0189", LEAN, folder, core)
            for label, sub, expected in (
                    ("road only", _SUB, "different"),
                    ("all nodes", _SUB.replace("truckOrder (.inl i)", "truckOrder i"), "unknown"),
                    ("inactive", _SUB.replace("(∀ k i j,", "(∀ k, (x k).active = false) ∧ (∀ k i j,"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
