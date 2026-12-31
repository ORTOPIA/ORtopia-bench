"""Order embeddings, strict bounds and sums with an omitted diagonal."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_derive


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
abbrev Decision (n : Nat) := (Fin n → Fin n → Bool) × Nat
private def weight (b : Bool) : ℝ := if b then 1 else 0
private def length (u v : ℝ) : ℝ :=
  Classical.epsilon (fun y : ℝ => 0 ≤ y ∧ y*y = u^2 + v^2)
def model (n : Nat) : ModelJudge.Model Nat (Decision n) ℝ where
  Raw := fun _ => Decision n
  accepts := fun _ => True
  feasible := fun d x =>
    x.2 < d ∧
    (∀ i, x.1 i i = false ∧ (∑ j, weight (x.1 i j)) ≤ (d : ℝ)) ∧
    (∀ i j, (x.2 : ℝ) + weight (x.1 i j) ≤ (d : ℝ))
  observe := fun _ x => x
  value := fun d x => length x.2 d
  sense := .max
end WholeReference
def gold (n : Nat) := WholeReference.model n
"""

_SUBMISSION = """
def submitted (n : Nat) : ModelJudge.Model Nat (WholeReference.Decision n) ℝ where
  Raw := fun _ => WholeReference.Decision n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i, (∑ j, if j ≠ i then (if x.1 i j then (1 : Nat) else 0) else 0) ≤ d) ∧
    (∀ i j, (x.2 : Int) + (if x.1 i j then 1 else 0) ≤ (d : Int)) ∧
    (x.2 : Int) ≤ (d : Int) - 1 ∧ (∀ i, x.1 i i = false)
  observe := fun _ x => x
  value := fun d x => Real.sqrt ((x.2 : ℝ)^2 + (d : ℝ)^2)
  sense := .max
"""


class SolverDeriveTest(unittest.TestCase):
    def test_mixed_domains_select_a_proof_only(self):
        compiled = {"feasible": _SUBMISSION + "\n#exit"}
        self.assertTrue(solver_derive.applicable(_REFERENCE, compiled))
        self.assertFalse(solver_derive.applicable(_REFERENCE, {"feasible": "True"}))
        self.assertNotIn("#exit", solver_derive.source(_REFERENCE, compiled))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_transfers(self):
        modules = (*solver_derive.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {module}\n" for module in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("zero diagonal", _REFERENCE, _SUBMISSION, "equivalent"),
            ("missing constraint", _REFERENCE, _SUBMISSION.replace(" ∧ (∀ i, x.1 i i = false)", ""), "unknown"),
            ("nonzero diagonal", _REFERENCE.replace("= false", "= true"),
             _SUBMISSION.replace("= false", "= true"), "unknown"),
            ("wrong integer bound", _REFERENCE, _SUBMISSION.replace(" - 1 ∧", " - 2 ∧"), "unknown"),
            ("wrong objective", _REFERENCE, _SUBMISSION.replace("(d : ℝ)^2", "(d : ℝ)^2 + 1"), "unknown"),
            ("wrong sense", _REFERENCE, _SUBMISSION.replace(".max", ".min"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, status in cases:
                with self.subTest(name=name):
                    body = solver_derive.source(ref, {"feasible": sub})
                    result = kernel._proof_result(compiler, core, header + ref + sub + body)
                    self.assertEqual(result, (status, None, None))


if __name__ == "__main__":
    unittest.main()
