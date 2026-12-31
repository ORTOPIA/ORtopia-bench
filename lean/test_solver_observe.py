"""Exercise evaluation of higher-order arguments and the original domain."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_search

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
REF = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  dim : Nat
  Result : Type
structure Input (p : Parameter) where
  shift : ℝ
  path : ((Fin p.dim → ℝ) → Fin p.dim → ℝ) → ℝ → Fin p.dim → ℝ
  measure : (ℝ → ℝ) → p.Result
structure Plan (p : Parameter) where
  action : (Fin p.dim → ℝ) → Fin p.dim → ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) p.Result where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun _ x => ∀ u i, x.action u i = min (u i) 0
  observe := fun _ x => x
  value := fun d _ => d.measure (fun t => ∑ i, d.path (fun _ _ => -d.shift) t i)
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (p : GParam) := p.Result
"""
SUB = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun _ x => ∀ u i, x.action u i = min 0 (u i)
  observe := fun _ x => x
  value := fun d x => d.measure (fun t => ∑ i, d.path x.action t i)
  sense := .min
"""


@unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
class EvaluationTest(unittest.TestCase):
    def test_higher_order_witness(self):
        head = ("import Mathlib.Data.Real.Basic\nimport PlanGraph\nimport GraphTransfer\n"
                "import Pilot\n" + kernel.OPTIONS)
        compiler = kernel.basis.with_mathlib(LEAN)
        previous = {"separation": {"completed": 1, "admitted_indices": [0]}}
        with tempfile.TemporaryDirectory() as temp, proof_limits.proof_window():
            core = kernel._core(LEAN, Path(temp))
            for ref, sub, status in [
                (REF, SUB, "different"),
                (REF, SUB.replace("d.path x.action", "d.path (fun _ _ => -d.shift)"), "unknown"),
                (REF.replace("=> True", "=> False"), SUB, "unknown"),
            ]:
                result, trace = solver_search.separate(kernel._proof_result, compiler, core,
                        head + ref + sub, ref, {}, 1, previous=previous)
                self.assertNotIn("issue", trace)
                self.assertEqual(trace.get("profiles"), ["evaluate-function"])
                self.assertEqual(result, status)


if __name__ == "__main__":
    unittest.main()
