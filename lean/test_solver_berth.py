"""Test exposed diagonals in time and position orderings."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_berth, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "(Plan.before x) v1 v2 (Plan.left x) v1 v2"}
_SUB = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  feasible := fun d x =>
    (∀ k, (x.berthStart k).val+1+d.length k ≤ p.positions ∧ x.begin k ≤ x.finish k) ∧
    (∀ k j, k ≠ j → (x.before k j → x.finish k < x.begin j) ∧
        (x.left k j → x.berthStart k < x.berthStart j)) ∧
    (∀ k, @diag@)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class BerthTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_diagonals(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/05_aviation_rail_maritime_ports"
                  / "Berth-Crane-Worker-Truck-Scheduling_TRE_2021")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_berth.applicable(ref, _HINT))
        self.assertFalse(solver_berth.applicable(ref, dict(_HINT, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0206", LEAN, folder, core)
            for key in ("before", "left"):
                data = dict(_HINT)
                if key == "left":
                    data["feasible"] += " (Plan.before x) v3 v3"
                self.assertEqual(solver_berth.profile(ref, data), "berth-" + key)
                for fixed in (False, True):
                    with self.subTest(key=key, fixed=fixed), proof_limits.proof_window():
                        diag = f"x.{key} k k = false" if fixed else "x.begin k ≤ x.finish k"
                        sub = _SUB.replace("@diag@", diag)
                        src = solver_search._header(header + sub, solver_witness.IMPORTS)
                        src += solver_berth.trial(ref, data) + "end\n"
                        want = ("unknown", (1, 1, None), None) if fixed else ("different", (1, 1, 0), None)
                        self.assertEqual(kernel._proof_result(compiler, core, src, 1), want)


if __name__ == "__main__":
    unittest.main()
