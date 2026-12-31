"""Optional direct services must respect a reference's strict endpoint order."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_ordered_service


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  states : Nat
  slots : Nat
abbrev State (p : Parameter) := Fin p.states
abbrev Slot (p : Parameter) := Fin p.slots
structure Input (p : Parameter) where
  mass : State p → ℝ
  enabled : Fin 2 → Fin 2 → Slot p → Bool
  length : Fin 2 → Fin 2 → Slot p → Nat
structure Schedule (p : Parameter) (w : State p) where
  link : Fin 2 → Fin 2 → Slot p → Option (Fin 1)
structure Plan (p : Parameter) where
  inState : (w : State p) → Schedule p w
def valid {p : Parameter} (d : Input p) (x : Plan p) (w : State p) : Prop :=
  let s := x.inState w
  ∀ i j t, (s.link i j t).isSome = true → d.enabled i j t = true ∧ i < j
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.slots ∧ (∑ w, d.mass w) = 1 ∧
    ∀ i j t, d.enabled i j t = true → 0 < d.length i j t
  feasible := fun d x => ∀ w, valid d x w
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
  feasible := fun d x => ∀ w i j t,
    (x.inState w).link i j t = Option.some 0 → d.enabled i j t = true
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""
_ORDERED = _SUBMISSION.replace("d.enabled i j t = true", "d.enabled i j t = true ∧ i < j")


class SolverOrderedServiceTest(unittest.TestCase):
    def test_selector(self):
        compiled = {"observe": "x", "feasible": _SUBMISSION + "\n#exit"}
        self.assertTrue(solver_ordered_service.applicable(_REFERENCE, compiled))
        self.assertNotIn("#exit", solver_ordered_service.trial(_REFERENCE, compiled))
        self.assertFalse(solver_ordered_service.applicable(_REFERENCE, dict(compiled, observe="x.1")))
        self.assertFalse(solver_ordered_service.applicable(_REFERENCE.replace("i < j", "i ≤ j"), compiled))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_endpoint_order(self):
        modules = (*solver_ordered_service.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {name}\n" for name in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for sub, status, index in ((_SUBMISSION, "different", 0), (_ORDERED, "unknown", None)):
                with self.subTest(status=status):
                    compiled = {"observe": "x", "feasible": sub}
                    trial = solver_ordered_service.trial(_REFERENCE, compiled)
                    text = header + _REFERENCE + sub + trial + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, text, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
