"""Verify that quantifying over assigned vehicles can leave a depot free."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_depot_image as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_ALIASES = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
"""
_SUB = """
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i k, 0 ≤ x.load i k ∧ x.load i k ≤ d.capacity) ∧
    (∀ i k, ((∃ v, i = Sum.inr (.inr (.inl (d.fromDepot v)))) ∨
      (∃ v, i = Sum.inr (.inr (.inr (d.toDepot v))))) → x.load i k = 0)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""
_HINT = {"raw_type": "(GPlan p)", "observe": "x", "feasible": _SUB}
_ALL_STARTS = _SUB.replace("∃ v, i = Sum.inr (.inr (.inl (d.fromDepot v)))",
                           "∃ a : Fin p.startDepots, i = Sum.inr (.inr (.inl a))")


class DepotImageTests(unittest.TestCase):
    def test_scope(self):
        ref = ("startDepots endDepots fromDepot toDepot private def resources "
               "isPassenger i = false → x.load i k = 0 physicalStation batteryCapacity")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="x.1")))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, feasible=_ALL_STARTS)))
        self.assertFalse(strategy.applicable(ref.replace("isPassenger", "isPickup"), _HINT))
        self.assertNotIn("#exit", strategy.source(ref, dict(_HINT, feasible=_SUB + "#exit")))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_assigned_depot_image(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/03a_public_transit_shared_mobility"
                  / "Electric-Ridesharing-With-Time-Priced-Charging_TRE_2025")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        prefix = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        prefix += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        proof = strategy.source(ref, _HINT)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0055", LEAN, folder, core)
            for label, sub, expected in (
                    ("vehicle image", _SUB, "different"),
                    ("all starts", _ALL_STARTS, "unknown"),
                    ("identity", "def submitted := WholeReference.model\n", "unknown")):
                with self.subTest(label=label), proof_limits.proof_window(), proof_limits.attempt_window(45):
                    src = solver_search._header(prefix + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
