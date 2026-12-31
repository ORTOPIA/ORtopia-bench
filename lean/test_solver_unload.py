"""An ignored edge can remain part of the public plan."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_unload


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  orders : Nat
  fleet : Nat
abbrev Order (p : Parameter) := Fin p.orders
abbrev Vehicle (p : Parameter) := Fin p.fleet
abbrev Stop (p : Parameter) := Order p × Bool
abbrev Node (p : Parameter) := Sum (Fin 4) (Stop p)
structure Input (p : Parameter) where
  allowed : Node p → Node p → Bool
  penalty : ℝ
structure Plan (p : Parameter) where
  chosen : Node p → Node p → Vehicle p → Bool
  weight : Vehicle p → ℝ
private def valid {p : Parameter} (d : Input p) := ∀ i, d.allowed i i = false
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.penalty ∧ valid d
  feasible := fun d x =>
    (∀ i j k, d.allowed i j = false → x.chosen i j k = false) ∧
    (∀ k, 1 ≤ x.weight k) ∧
    (∀ k, (∑ i, ∑ j, if x.chosen i j k then (1:ℝ) else 0) = 4)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_SUBMISSION = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ k, 1 ≤ x.weight k) ∧
    (∀ k, (∑ i, ∑ j, if WholeReference.Input.allowed d i j ∧
      WholeReference.Plan.chosen x i j k then (1:ℝ) else 0) = 4)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""
_CLOSED = _SUBMISSION.replace(
    "(∀ k, 1 ≤ x.weight k)",
    "(∀ i j k, d.allowed i j = false → x.chosen i j k = false) ∧ (∀ k, 1 ≤ x.weight k)",
)


class SolverUnloadTest(unittest.TestCase):
    def test_selects_observed_edges(self):
        compiled = {"observe": "x", "feasible": _SUBMISSION + "\n#exit"}
        self.assertTrue(solver_unload.applicable(_REFERENCE, compiled))
        self.assertNotIn("#exit", solver_unload.trial(_REFERENCE, compiled))
        self.assertFalse(solver_unload.applicable(_REFERENCE, dict(compiled, observe="x.1")))
        self.assertFalse(solver_unload.applicable(_REFERENCE.replace("Fin 4", "Fin 3"), compiled))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_edge_masks(self):
        modules = (*solver_unload.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {module}\n" for module in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for sub, status, index in ((_SUBMISSION, "different", 0), (_CLOSED, "unknown", None)):
                with self.subTest(status=status):
                    compiled = {"observe": "x", "feasible": sub}
                    trial = solver_unload.trial(_REFERENCE, compiled)
                    text = header + _REFERENCE + sub + trial + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, text, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
