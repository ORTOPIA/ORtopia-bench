"""A retained loop is a witness only when the public observation exposes it."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_cut, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".connectivity .retained List.foldr"}
_SUB = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) Int where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  feasible := fun d x => ∀ e ∈ d.edges, x.retained e = false
  observe := fun d x => x
  value := fun _ _ => 0
  sense := .max
"""


class CutTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_retained_loop(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/12_general_optimization_network_modeling"
                  / "Color-Constrained-Network-Grouping_IJOC(UTD-24)_2026")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_cut.applicable(ref, _HINT))
        self.assertFalse(solver_cut.applicable(ref, dict(_HINT, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0435", LEAN, folder, core)
            for masked, status, index in ((False, "different", 0), (True, "unknown", None)):
                with self.subTest(masked=masked), proof_limits.proof_window():
                    sub = (_SUB.replace("observe := fun d x => x",
                                        "observe := (WholeReference.model p).observe") if masked else _SUB)
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_cut.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
