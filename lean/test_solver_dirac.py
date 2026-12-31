"""The first action need not vanish even with no future stages."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_dirac, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "Fin.val .support .action Measurable"}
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
    (∀ t : T p, t.val = 0 → ∀ w ∈ d.support, ∀ i, x.action t w i = 0) ∧
    (∀ t i, Measurable (fun w => x.action t w i))
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class DiracTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_first_stage(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/12_general_optimization_network_modeling"
                  / "Multistage-Resource-Allocation-Under-Uncertainty_OR(UTD-24)_2024")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_dirac.applicable(ref, _HINT))
        self.assertFalse(solver_dirac.applicable(ref, dict(_HINT, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0082", LEAN, folder, core)
            for action, status, index in ((0, "different", 0), (1, "unknown", None)):
                with self.subTest(action=action), proof_limits.proof_window():
                    sub = _SUB.replace("w i = 0", f"w i = {action}")
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_dirac.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
