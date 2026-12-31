"""A zero-length service horizon still has an observable initial state."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_initial_wait


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
namespace WholeReference
structure Parameter where
  locations : Nat
  shifts : Nat
  units : Nat
abbrev Site (p : Parameter) := Fin p.locations
abbrev Agent (p : Parameter) := Fin p.units
abbrev Time (p : Parameter) := Fin (p.shifts + 1)
structure Input (p : Parameter) where
  base : Agent p → Site p
  rate : ℝ
structure Plan (p : Parameter) where
  atSite : Agent p → Time p → Site p → Bool
  delay : Agent p → Time p → ℝ
structure Decision (p : Parameter) extends Plan p where
  reserve : Agent p → ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < d.rate
  feasible := fun d x => ∀ k, 0 ≤ x.reserve k ∧
    (∀ h, x.atSite k 0 h = true ↔ h = d.base k) ∧ ∀ i, 0 ≤ x.delay k i
  observe := fun _ x => x.toPlan
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""
_SUBMISSION = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p × (WholeReference.Agent p → ℝ)
  accepts := fun _ => True
  feasible := fun d x => ∀ k,
    WholeReference.Plan.delay (Prod.fst x) k 0 = 0 ∧ 0 ≤ x.2 k ∧
    (∀ h, x.1.atSite k 0 h = true ↔ h = d.base k) ∧ ∀ i, 0 ≤ x.1.delay k i
  observe := fun _ x => x.1
  value := fun _ _ => 0
  sense := .min
"""


class SolverInitialWaitTest(unittest.TestCase):
    def test_state_and_observation_selection(self):
        compiled = {"observe": "(Prod.fst x)", "feasible": _SUBMISSION + "\n#exit"}
        self.assertTrue(solver_initial_wait.applicable(_REFERENCE, compiled))
        self.assertNotIn("#exit", solver_initial_wait.trial(_REFERENCE, compiled))
        self.assertFalse(solver_initial_wait.applicable(_REFERENCE, dict(compiled, observe="x")))
        self.assertFalse(solver_initial_wait.applicable(_REFERENCE.replace(" + 1", ""), compiled))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_initial_states(self):
        modules = (*solver_initial_wait.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {name}\n" for name in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        flexible = _SUBMISSION.replace("k 0 = 0", "k 0 ≥ 0")
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for sub, status, index in ((_SUBMISSION, "different", 0), (flexible, "unknown", None)):
                with self.subTest(status=status):
                    compiled = {"observe": "(Prod.fst x)", "feasible": sub}
                    trial = solver_initial_wait.trial(_REFERENCE, compiled)
                    text = header + _REFERENCE + sub + trial + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, text, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
