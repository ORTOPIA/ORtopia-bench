"""A posterior increment can be negative on the public input domain."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_uncertainty as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_ALIASES = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
"""
_ROW = "(∀ t : T p, step t ≥ 0)"
_RULE = """
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    let signal := fun (t : T p) (m : Fin 2) =>
      if t.val = 0 then d.oldHuman 0 else d.humanSpeed
    let k := fun (t : T p) (i : Sample p) =>
      d.kernelScale * Real.exp ((-1/2) * ∑ m, (signal t m - d.sample i m)^2)
    let step := fun t => d.kernelScale - ∑ i, ∑ j, d.gramInverse i j * k t i * k t j
    @rows@
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""
_HINT = {"raw_type": "(GPlan p)", "observe": "x", "feasible": _RULE.replace("@rows@", _ROW)}


class UncertaintyTests(unittest.TestCase):
    def test_scope_and_isolation(self):
        ref = ("def exponential def normalQuantile def uncertainty def lag "
               "x.variance t.succ inverse (gram d)")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="x.1")))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, feasible=_ROW)))
        self.assertFalse(strategy.applicable(ref.replace("def uncertainty", "def mean"), _HINT))
        proof = strategy.source(ref, dict(_HINT, feasible=_HINT["feasible"] + "\n#exit"))
        self.assertNotIn("#exit", proof)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_step_bound(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/03b_road_planning_vehicle_control"
                  / "Human-Autonomous-Mixed-Platoon-Predictive-Control_TRC_2024")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        proof = strategy.source(ref, _HINT)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0479", LEAN, folder, core)
            for name, row, expected in (
                ("first row", _ROW + " ∧ True", "different"),
                ("last row", "True ∧ " + _ROW, "different"),
                ("allow loss", _ROW.replace("≥ 0", "≥ -1/2"), "unknown"),
                ("identity", None, "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window(), proof_limits.attempt_window(45):
                    sub = _RULE.replace("@rows@", row) if row else "def submitted := WholeReference.model\n"
                    src = solver_search._header(header + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
