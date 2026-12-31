"""Simultaneous adverse levels can force a negative road capacity."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_road_capacity, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "∃ flow .nominal .source .target .available .volume ∑"}
_SUB = """
open CompleteReliefEpigraph
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue := WholeReference.Value
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  feasible := fun d x =>
    (∀ t i, 0 ≤ x.stock t i) ∧ (∀ i, (∑ t, d.storing t * x.stock t i) ≤ d.space i) ∧
    ∀ (hit : IL p ℝ) (demand : TIL p ℝ) (usage : IL p ℝ)
      (supply : TIL p ℝ) (avail : EL p ℝ),
    ((∀ i l, hit i l = 0 ∨ hit i l = 1) ∧
      (∀ e l, (d.available e l).lower ≤ avail e l ∧ avail e l ≤ (d.available e l).upper)) →
    ∃ (a b c : TI p ℝ) (flow : T p → E p → ℝ),
      (∀ t i, a t i + b t i + c t i = x.stock t i) ∧ (∀ t e, 0 ≤ flow t e) ∧
      (∀ e i, (i = d.source e ∨ i = d.target e) →
        let cap := (∑ l, hit i l * avail e l) + d.nominal e * (1 - ∑ l, hit i l)
        (∑ t, d.volume t * flow t e) ≤ cap) ∧ 0 ≤ x.allowance
  observe := fun _ x => x
  value := fun _ x => x.allowance
  sense := .min
"""


class RoadCapacityTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_hit_sum(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/10_emergency_response"
                  / "Disaster-Relief-Warehouse-And-Inventory-Prepositioning_TRC_2022")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_road_capacity.applicable(ref, _HINT))
        self.assertFalse(solver_road_capacity.applicable(ref, dict(_HINT, observe="x.1")))
        self.assertFalse(solver_road_capacity.applicable(ref, dict(_HINT, feasible=".nominal")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0464", LEAN, folder, core)
            for rhs, want in (("cap", ("different", (1, 1, 0), None)),
                              ("max 0 cap", ("unknown", (1, 1, None), None))):
                with self.subTest(rhs=rhs), proof_limits.proof_window():
                    sub = _SUB.replace("≤ cap)", "≤ " + rhs + ")")
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_road_capacity.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), want)


if __name__ == "__main__":
    unittest.main()
