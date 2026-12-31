"""Check Mask graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_empty_mask as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "Nat ∑ .eligible .fleet"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := positiveLoad p
  sense := .min
  observe := fun _ x => x
  feasible := fun d x =>
    (∀ i, ∃ n : Nat, x.opened i = (n:ℝ)) ∧
    (∀ k, ∃ n : Nat, x.selected k = (n:ℝ)) ∧
    (∀ i j, ∃ n : Nat, x.allocation i j = (n:ℝ)) ∧
    (∀ i, ∃ n : Nat, x.fleet i = (n:ℝ)) ∧
    (∀ i j, if d.eligible i j then True else x.allocation i j = 0) ∧
    (∀ j, (∑ i, if d.eligible i j then x.allocation i j else 0) +
         (∑ k, if d.visits k j then x.selected k else 0) = 1) ∧
    (∀ i, (∑ j, if d.eligible i j then d.demand j * x.allocation i j else 0) +
         (∑ k, if d.starts k i then d.routeLoad k * x.selected k else 0) ≤ d.capacity i * x.opened i) ∧
    (∀ i j, if d.eligible i j then x.allocation i j ≤ x.opened i else True) ∧
    (∀ i j, (∑ k, if d.linked i j k then x.selected k else 0) ≤ x.opened i) ∧
    (∀ i, x.fleet i = ∑ k, if d.starts k i then x.selected k else 0) ∧
    (∑ j, if (∑ i, if d.eligible i j then (1:Nat) else 0) = 0 then d.demand j else 0)
      ≤ d.vehicleCap * (∑ i, x.fleet i)
  value := fun d x =>
    d.facilityWeight * (∑ i, d.fixed i * x.opened i) +
    (d.routeWeight * (∑ k, d.routeCost k * x.selected k) +
     d.assignWeight * (∑ i, ∑ j, if d.eligible i j then d.directCost i j * x.allocation i j else 0))
"""


class MaskTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01b_warehousing_supply_chain_planning"
                  / "Facility-Or-Route-Service_TRB_2021")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0414", LEAN, folder, core)
            for label, sub, expected in (
                    ("empty support", _SUB, "equivalent"),
                    ("singleton instead", _SUB.replace("= 0 then d.demand", "= 1 then d.demand"), "unknown"),
                    ("wrong price", _SUB.replace("d.assignWeight", "d.routeWeight"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
