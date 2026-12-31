"""A packed auxiliary tuple must preserve the entire public graph."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_projected_rows as projected


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_COMPILED = {"raw_type": "(GPlan p × (ℝ × ℝ))", "observe": "(Prod.fst x)"}

_REFERENCE = """
namespace WholeReference
structure Allocation (p : Nat) where
  publicPart : Fin p → ℝ
  low : ℝ
  high : ℝ
def legal {p : Nat} (x : Allocation p) :=
  ∀ i, x.low ≤ x.publicPart i ∧ x.publicPart i ≤ x.high
def model (p : Nat) : ModelJudge.Model ℝ (Fin p → ℝ) ℝ where
  Raw := fun _ => Allocation p
  accepts := fun _ => True
  feasible := fun _ x => legal x
  observe := fun _ x => x.publicPart
  value := fun _ x => x.high - x.low
  sense := .min
end WholeReference
def gold := WholeReference.model
"""

_SUB = """
def submitted (p : Nat) : ModelJudge.Model ℝ (Fin p → ℝ) ℝ where
  Raw := fun _ => (Fin p → ℝ) × ℝ × ℝ
  accepts := fun _ => False
  feasible := fun d x => (∀ i, x.2.1 ≤ x.1 i) ∧ (∀ i, x.1 i + d*0 ≤ x.2.2)
  observe := fun _ x => x.1
  value := fun _ x => x.2.2 - x.2.1
  sense := .min
"""


class ProjectedRowsTest(unittest.TestCase):
    def test_match(self):
        self.assertTrue(projected.applicable(_REFERENCE, _COMPILED))
        self.assertFalse(projected.applicable(_REFERENCE, dict(_COMPILED, observe="x")))
        self.assertNotIn("#exit", projected.source(_REFERENCE, dict(_COMPILED, observe="#exit")))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_all_rows_and_exact_value(self):
        header = "".join(f"import {m}\n" for m in (*projected.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot"))
        body = projected.source(_REFERENCE, _COMPILED)
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, submission, expected in (
                ("same rows", _SUB, "equivalent"),
                ("strict inequality", _SUB.replace("≤ x.2.2", "< x.2.2"), "unknown"),
                ("off by one", _SUB.replace("x.2.2 - x.2.1", "x.2.2 - x.2.1 + 1"), "unknown"),
                ("wrong projection", _SUB.replace("=> x.1\n", "=> fun i => x.1 i + 1\n"), "unknown"),
            ):
                with self.subTest(name=name):
                    lean = header + kernel.OPTIONS + _REFERENCE + submission + body
                    self.assertEqual(kernel._proof_result(compiler, core, lean), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
