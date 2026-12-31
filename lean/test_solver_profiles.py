"""Check the separation of abstract states, including a non-separable control."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_inputs, solver_profiles, solver_search

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
REFERENCE = """
namespace WholeReference
structure Parameter where
  size : Nat
  State : Type
structure Input (p : Parameter) where
  visible : p.State → Bool
  enabled : Prop
structure Plan (p : Parameter) where
  select : p.State → Fin p.size → Prop
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.size
  feasible := fun d x => ∀ i u v, d.visible u = d.visible v → (x.select u i ↔ x.select v i)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (_ : GParam) := ℝ
"""

SUBMITTED = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => False
  feasible := fun d x => True
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class SolverProfilesTest(unittest.TestCase):
    def test_bounded_templates_only(self):
        self.assertEqual(list(solver_profiles.proposals(REFERENCE, [])), [])
        pairs = solver_inputs.candidates(REFERENCE)
        proposals = list(solver_profiles.proposals(REFERENCE, pairs))
        self.assertEqual(proposals[0][2], "state-event")
        self.assertIn("Bool", proposals[0][0][0])
        self.assertTrue(all("#exit" not in str(x) for x in
                            solver_profiles.proposals(REFERENCE + "-- #exit", pairs)))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_state_and_domain(self):
        compiler = kernel.basis.with_mathlib(LEAN)
        header = "import Mathlib.Data.Real.Basic\nimport PlanGraph\nimport GraphTransfer\nimport Pilot\n"
        with tempfile.TemporaryDirectory() as cache:
            work = kernel._core(LEAN, Path(cache))
            for name, ref, sub, expected in (
                ("hidden state", REFERENCE, SUBMITTED, "different"),
                ("same policy class", REFERENCE, "def submitted := WholeReference.model\n", "unknown"),
                ("reference rejects", REFERENCE.replace("0 < p.size", "False"), SUBMITTED, "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    prefix = header + kernel.OPTIONS + ref + sub
                    status, trace = solver_search.separate(kernel._proof_result, compiler, work, prefix,
                                                          ref, {}, 1, diversify=True)
                    self.assertNotIn("issue", trace)
                    self.assertEqual(status, expected)
                    self.assertEqual(trace["attempted"], 1)
                    self.assertEqual(trace["profiles"], ["state-event"])
                    self.assertEqual(trace.get("witness_index"), 0 if status == "different" else None)


if __name__ == "__main__":
    unittest.main()
