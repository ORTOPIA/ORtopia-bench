"""Exercise a unit-demand probe against both allocation rules."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
HINT = {"observe": "x", "raw_type": "(GPlan p)", "feasible": "AllocationVariants.Input.mass d"}
MODEL = """
open AllocationVariants
def submitted (n : Nat) : ModelJudge.Model (Input n) (Plan n) ℝ where
  Raw := fun _ => Plan n
  accepts := fun _ => True
  feasible := fun d x => True ∧ (∀ s ∈ x, d.target ≤ d.mass 1) ∧ True
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class AllocationTests(unittest.TestCase):
    def test_no_positive_inference_from_disjunction(self):
        with proof_limits.proof_window():
            for verdict in ("equivalent", "unknown", "different"):
                result, _ = solver_search.separate_allocation(
                    lambda *_: (verdict, None, None), None, None, "", HINT)
                self.assertEqual(result, "different" if verdict == "different" else "unknown")
            result, trace = solver_search.separate_allocation(None, None, None, "", dict(HINT, observe="other"))
            self.assertEqual((result, trace), ("unknown", {}))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_mass_index(self):
        compiler = kernel.basis.with_mathlib(LEAN)
        folder = kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery/Fair-Vehicle-Routing-With-Partial-Deliveries_TS_2026"
        kernel.basis.verify_allocation_conventions(folder)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            kernel.basis.compile_module(compiler, core, folder / "lean/AllocationVariants.lean")
            header = "import PlanGraph\nimport GraphTransfer\nimport AllocationVariants\nimport Pilot\n" + kernel.OPTIONS
            header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
            for label, model, expected in (
                    ("shifted", MODEL, "different"),
                    ("first mass", MODEL.replace("d.mass 1", "d.mass 0"), "unknown"),
                    ("one variant", "def submitted := AllocationVariants.model .wholeUnits\n", "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    verdict, trace = solver_search.separate_allocation(
                        kernel._proof_result, compiler, core, header + model, HINT)
                    self.assertNotIn("issue", trace["allocation"])
                    self.assertEqual(verdict, expected)


if __name__ == "__main__":
    unittest.main()
