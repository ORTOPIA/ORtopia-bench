"""A projected departure must still describe the flight being operated."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_event_clock, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "raw_type": "((GPlan p) × ((WholeReference.Pos p) → "
         "((WholeReference.Customer p) → (ℝ))) × ((Fin (p.middleStops+1)) → ((WholeReference.Customer p) → (ℝ)))))",
         "feasible": "Plan.droneDeparture (Prod.fst x) Prod.fst (Prod.snd x) Fin.last "
                     "Plan.fly Plan.truckDeparture"}
_SUB = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × (Pos p → Customer p → ℝ) × (Interval p → Customer p → ℝ)
  accepts := (WholeReference.model p).accepts
  feasible := fun d x =>
    x.1.atNode 0 = d.depot ∧ x.1.atNode (Fin.last (p.middleStops+1)) = d.terminal ∧
    (∀ i, x.1.droneDeparture i = x.2.1 (Fin.last (p.middleStops+1)) i ∧
      x.1.droneArrival i = x.2.2 (Fin.last p.middleStops) i) ∧
    (∀ i u s, x.1.fly i u s = true → x.2.1 s i ≤ x.1.truckDeparture s ∧ @link@)
  observe := fun _ x => x.1
  value := fun _ x => x.1.completion
  sense := .min
"""


class EventClockTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_linking_of_active_departure(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/06_unmanned_aerial_vehicles"
                  / "Truck-Multi-Drone-Delivery_TRE_2022")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_event_clock.applicable(ref, _HINT))
        self.assertFalse(solver_event_clock.applicable(ref, dict(_HINT, observe="x")))
        self.assertFalse(solver_event_clock.applicable(ref, dict(_HINT, feasible="Plan.fly")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0191", LEAN, folder, core)
            for link, want in (("True", ("different", (1, 1, 0), None)),
                               ("x.1.droneDeparture i = x.2.1 s i", ("unknown", (1, 1, None), None))):
                with self.subTest(link=link), proof_limits.proof_window():
                    sub = _SUB.replace("@link@", link)
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_event_clock.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), want)


if __name__ == "__main__":
    unittest.main()
