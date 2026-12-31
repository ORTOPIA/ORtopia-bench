"""Charges on unused aircraft slots remain part of the observed plan."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_flight_slots as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_ALIASES = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
"""
_PREFIX = """(let usable := min p.inputSlots (p.horizon / (d.turnaround + d.minFlight))
    ∀ n : Plane p, ∀ m : Slot p, m.val < usable → x.flight n m = none → x.charge n m = 0)"""
_BOUNDS = "(∀ n m, x.remaining n m ≤ d.maxBattery ∧ x.arrival n m ≤ p.horizon)"
_RULE = """
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => @rows@
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .max
"""
_HINT = {"raw_type": "(GPlan p)", "observe": "x", "feasible": _PREFIX}


class FlightSlotTests(unittest.TestCase):
    def test_scope_and_isolation(self):
        ref = ("def slotOk def ticketOk def parked def airborne def carries "
               "x.ticket g = some def previous")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="x.1")))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, feasible=_BOUNDS)))
        self.assertFalse(strategy.applicable(ref.replace("def slotOk", "def capacity"), _HINT))
        proof = strategy.source(ref, dict(_HINT, feasible=_PREFIX + "\n#exit"))
        self.assertNotIn("#exit", proof)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_tail(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/05_aviation_rail_maritime_ports"
                  / "Shared-Urban-Air-Mobility-Scheduling_TRE_2026")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        proof = strategy.source(ref, _HINT)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0161", LEAN, folder, core)
            for name, row, expected in (
                ("prefix only", _PREFIX, "different"),
                ("nested", _BOUNDS + " ∧ (" + _PREFIX + " ∧ True)", "different"),
                ("all slots", _PREFIX.replace("< usable", "< p.inputSlots"), "unknown"),
                ("extra check", _PREFIX + " ∧ (∀ n m, x.flight n m = none → x.charge n m = 0)", "unknown"),
                ("identity", None, "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window(), proof_limits.attempt_window(45):
                    sub = _RULE.replace("@rows@", row) if row else "def submitted := WholeReference.model\n"
                    src = solver_search._header(header + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
