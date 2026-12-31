"""The fixed pilot route must retain admission, observations and objective."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import proof_limits
from whole import general_kernel as kernel, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_CASE = """
abbrev GParam := Nat
abbrev GPlan (_ : GParam) := Nat
abbrev GValue (_ : GParam) := Nat
abbrev GInput (_ : GParam) := Bool → Bool → Bool

namespace Contract
structure X where
  amount : Nat
def asModel (_ : Nat) (condition : (Bool → Bool → Bool) → Prop) :
    ModelJudge.Model (Bool → Bool → Bool) Nat Nat where
  Raw := fun _ => X
  accepts := condition
  feasible := fun _ x => Pilot.binary x.amount ∧ True
  observe := fun _ x => x.amount
  value := fun _ x => x.amount
  sense := .min
end Contract
def Reference.model (_ : Nat) (d : Bool → Bool → Bool) : Prop :=
  ∀ i, ∃ j, d j i = true
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Nat
  accepts := fun _ => True
  feasible := fun d x =>
    (x = 0 ∨ x = 1) ∧ (∀ i, (∀ j, d j i = false) → x = 0)
  observe := fun _ x => x
  value := fun _ x => x
  sense := .min
"""


class ContractTests(unittest.TestCase):
    def test_fractional_probe_independent_of_scalar_timeout(self):
        def checked(_, __, source, samples):
            self.assertEqual(samples, 1)
            self.assertIn("testFraction", source)
            return "unknown", (1, 0, None), None

        with patch.object(solver_search.solver_capacity, "witness_applicable", return_value=True), \
                patch.object(solver_search.solver_capacity, "trial", return_value="testFraction"), \
                proof_limits.proof_window():
            result, trace = solver_search.separate(checked, None, None, "", "", {}, 1, diversify=True)
            self.assertEqual(result, "unknown")
            self.assertEqual(trace["profiles"], ["fractional-count"])

    @unittest.skipUnless(LEAN, "requires Lean")
    def test_pilot_proofs(self):
        header = "import GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for label, body, expected in (
                ("wrapped", _CASE, "equivalent"),
                ("not covered", _CASE.replace("∀ i, ∃ j, d j i = true", "True"), "unknown"),
                ("changed cost", _CASE.replace("value := fun _ x => x\n", "value := fun _ x => x+1\n"), "unknown"),
                ("changed plan", _CASE.replace("observe := fun _ x => x\n", "observe := fun _ x => x+1\n"), "unknown"),
            ):
                with self.subTest(label=label), proof_limits.proof_window():
                    result, trace = solver_search.prove_contract(kernel._proof_result, LEAN, core, header + body)
                    self.assertNotIn("issue", trace["pilot"])
                    self.assertEqual(result, expected)


if __name__ == "__main__":
    unittest.main()
