"""Certified agreement and deliberate near misses for swapped recursive states."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_recursion


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
namespace WholeReference
def model (p : Nat) : ModelJudge.Model Nat Bool Nat where
  Raw := fun _ => Bool
  accepts := fun _ => True
  feasible := fun _ _ => True
  observe := fun _ x => x
  value := fun d x => Nat.succ
    (Nat.rec (motive := fun _ => Nat → Bool → Nat)
      (fun a b => if b then a else 0)
      (fun i f a b => 1 + f (a + i) (!b)) p d x)
  sense := .min
end WholeReference
def gold (p : Nat) := WholeReference.model p
"""

_SUBMISSION = """
def submitted (p : Nat) : ModelJudge.Model Nat Bool Nat where
  Raw := fun _ => Bool
  accepts := fun _ => True
  feasible := fun _ _ => True
  observe := fun _ x => x
  value := fun d x => Nat.succ
    (Nat.rec (motive := fun _ => Bool → Nat → Nat)
      (fun b a => if b then a else 0)
      (fun i f b a => 1 + f (!b) (a + i)) p x d)
  sense := .min
"""


class SolverRecursionTest(unittest.TestCase):
    def test_detect_both_folds_without_splicing(self):
        self.assertTrue(solver_recursion.applicable(_REFERENCE, {"value": _SUBMISSION}))
        self.assertFalse(solver_recursion.applicable(_REFERENCE, {"value": "1"}))
        self.assertFalse(solver_recursion.applicable("", {"value": _SUBMISSION}))
        self.assertNotIn("#exit", solver_recursion.source(_REFERENCE + "#exit", {"value": "#exit"}))

    @unittest.skipUnless(LEAN, "requires Lean 4.8.0")
    def test_checked_recursion(self):
        header = "import PlanGraph\nimport GraphTransfer\nimport Pilot\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, submission, expected in (
                ("swapped axes", _SUBMISSION, "equivalent"),
                ("wrong base", _SUBMISSION.replace("else 0", "else 1"), "unknown"),
                ("wrong step", _SUBMISSION.replace("1 + f", "2 + f"), "unknown"),
                ("wrong input", _SUBMISSION.replace("p x d", "p x (d+1)"), "unknown"),
                ("wrong sense", _SUBMISSION.replace(".min", ".max"), "unknown"),
            ):
                with self.subTest(name=name):
                    body = solver_recursion.source(_REFERENCE, {"value": submission})
                    result = kernel._proof_result(LEAN, core, header + kernel.OPTIONS + _REFERENCE + submission + body)
                    self.assertEqual(result, (expected, None, None))


if __name__ == "__main__":
    unittest.main()
