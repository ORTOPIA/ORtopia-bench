"""Check the first transition and state aliasing, with independent repairs."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_history, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_SUB = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  feasible := fun d x => @rows@
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""

_CLOCK = """
    ∀ k (t : Fin p.horizon),
      let s : Int := t.val
      (∑ f, if d.origin f = k then
        (if x f 0 s then (1:Int) else 0) - (if x f 0 (s-1) then (1:Int) else 0)
        else 0) ≤ d.departCap k t
"""
_STATE = """
    (∀ w n, (∑ i, x.trucks w n i) ≤ d.fleet) ∧
    ∀ w v n, (∀ t, t < n → ∀ i, d.demand w t i = d.demand v t i) →
      ∀ i, x.trucks w n i = x.trucks v n i
"""


@unittest.skipUnless(LEAN, "requires Lean and mathlib")
class HistoryTests(unittest.TestCase):
    def run_pair(self, pid, path, hint, tag, rows, fixed):
        folder = kernel.basis.LEAN.parent / "optimization_problem_sets" / path
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        data = {"observe": "x", "feasible": hint}
        self.assertEqual(solver_history.profile(ref, data), tag)
        self.assertFalse(solver_history.applicable(ref, dict(data, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner(pid, LEAN, folder, core)
            for body, status, index in ((rows, "different", 0), (fixed, "unknown", None)):
                with self.subTest(status=status), proof_limits.proof_window():
                    sub = _SUB.replace("@rows@", body)
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_history.trial(ref, data) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), (status, (1, 1, index), None))

    def test_tick(self):
        self.run_pair("P0071", "05_aviation_rail_maritime_ports/"
                      "Airport-And-Airspace-Traffic-Scheduling_OR(UTD-24)_1998",
                      ".departCap Fin.val .low .high", "step-sample", _CLOCK,
                      _CLOCK.replace(":= t.val", ":= t.val + 1"))

    def test_equal_stocks(self):
        self.run_pair("P0501", "01b_warehousing_supply_chain_planning/"
                      "Stochastic-Hydrogen-Inventory-Routing_TRE_2026",
                      ".production .demand .trucks .stock", "history-merge", _STATE,
                      _STATE.replace("∀ t, t < n → ∀ i, d.demand w t i = d.demand v t i",
                                     "x.depot w n = x.depot v n ∧ x.stock w n = x.stock v n"))


if __name__ == "__main__":
    unittest.main()
