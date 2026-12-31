"""Probe a waiting platform before and after correcting the incoming arc."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_wait_arc, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".useArc .running ∑ Int"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  feasible := fun d x =>
    (∀ l a t, x.useArc l a t = true → legalArc d l a t) ∧
    (∀ l (n : Station) (t : Minute), (∑ a : Arc,
      let v := if a.val = 4 then 2 else dest a
      let len := if a.val < 4 then 1 else if a.val < 6 then d.running l
                 else if a.val < 8 then d.turnaround else d.deadhead l
      (if origin a = n.val ∧ x.useArc l a t = true then (1:Int) else 0) -
      (∑ s : Minute, if v = n.val ∧ s.val + len = t.val ∧ x.useArc l a s = true then (1:Int) else 0)) = 0) ∧
    True
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class WaitingTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_station_balance(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/04_urban_rail_transit"
                  / "Metro-Fleet-Timetable-Planning_TRB_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_wait_arc.applicable(ref, _HINT))
        self.assertFalse(solver_wait_arc.applicable(ref, dict(_HINT, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0409", LEAN, folder, core)
            for arrival, status, index in ((2, "different", 0), (1, "unknown", None)):
                with self.subTest(arrival=arrival), proof_limits.proof_window():
                    sub = _SUB.replace("then 2 else dest", f"then {arrival} else dest")
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_wait_arc.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
