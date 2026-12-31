"""The public projection must exclude every private lift before a refutation."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
namespace WholeReference
abbrev Parameter := Unit
structure Input (p : Parameter) where
  demand : ℝ
structure Plan (p : Parameter) where
  amount : ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.demand
  feasible := fun d x => x.amount = d.demand
  observe := fun _ x => x
  value := fun _ x => x.amount
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (_ : GParam) := ℝ
"""

_SUBMITTED = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p × (ℝ × ℝ)
  accepts := fun _ => True
  feasible := fun d x => x.1.amount = d.demand ∧ x.2.1 = 7
  observe := fun _ x => x.1
  value := fun _ x => x.1.amount
  sense := .min
"""


@unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
class PrivateLiftTest(unittest.TestCase):
    def test_refutation_uses_the_entire_fiber(self):
        header = "import Mathlib.Data.Real.Basic\nimport PlanGraph\nimport GraphTransfer\nimport Pilot\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            work = kernel._core(LEAN, Path(cache))
            for name, submission, expected in (
                ("one valid lift", _SUBMITTED, "unknown"),
                ("all lifts infeasible", _SUBMITTED.replace("= d.demand", "= 1"), "different"),
                ("all lifts cost more", _SUBMITTED.replace("=> x.1.amount\n", "=> x.1.amount + 1\n"),
                 "different"),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    prefix = header + kernel.OPTIONS + _REFERENCE + submission
                    status, trace = solver_search.separate(
                        kernel._proof_result, compiler, work, prefix, _REFERENCE, {}, 1)
                    self.assertNotIn("issue", trace)
                    self.assertEqual((status, trace["admitted_inputs"]), (expected, 1))
                    self.assertEqual(trace.get("witness_index"), 0 if status == "different" else None)


if __name__ == "__main__":
    unittest.main()
