"""Check strict vs weak arrival times on an admitted zero-length arc."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_zero_distance, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": ".speed .changeTime .source .sink .distance > "}
_SUB = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × (Site p → Site p → ℝ → ℝ)
  accepts := (WholeReference.model p).accepts
  feasible := fun d x =>
    (∀ u v, u ≠ v ∧ u ≠ Site.sink ∧ v ≠ Site.source → ∀ t : ℝ, t ≥ 0 →
      x.2 u v t > t ∧ d.speed 0 * x.2 u v t = d.speed 0 * t + d.distance u v) ∧ True
  observe := fun _ x => x.1
  value := fun _ _ => 0
  sense := .max
"""


class ArrivalTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_strict_arrival(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery"
                  / "Time-Dependent-Pickup-Delivery_TRB_2018")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_zero_distance.applicable(ref, _HINT))
        self.assertFalse(solver_zero_distance.applicable(ref, dict(_HINT, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0415", LEAN, folder, core)
            for op, status, index in ((">", "different", 0), ("≥", "unknown", None)):
                with self.subTest(op=op), proof_limits.proof_window():
                    sub = _SUB.replace("> t", f"{op} t")
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_zero_distance.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
