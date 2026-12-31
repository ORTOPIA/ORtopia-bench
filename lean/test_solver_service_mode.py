"""A service mode may require clearing an unused coach count."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_service_mode, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".mode .coaches"}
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
    (∀ i, if d.mode i = 2 then (x.coaches i = 1 ∨ x.coaches i = 2) else True) ∧
    (∀ o i j, 0 ≤ x.quantity o i j ∧ x.quantity o i j ≤ d.requested o j)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class ServiceTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_unused_count(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/05_aviation_rail_maritime_ports"
                  / "Multi-Mode-Rail-Express-Planning_TRE_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_service_mode.applicable(ref, _HINT))
        self.assertFalse(solver_service_mode.applicable(ref, dict(_HINT, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0353", LEAN, folder, core)
            for fallback, status, index in (("True", "different", 0), ("x.coaches i = 0", "unknown", None)):
                with self.subTest(fallback=fallback), proof_limits.proof_window():
                    sub = _SUB.replace("else True", f"else {fallback}")
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_service_mode.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
