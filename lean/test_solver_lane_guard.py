"""A minimum speed for valid neighboring lanes must not constrain an absent one."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_lane_guard


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
namespace WholeReference
abbrev Phase := Fin 6
abbrev Move := Fin 3
structure Parameter where
  cars : Nat
  streets : Nat
abbrev Agent (p : Parameter) := Fin p.cars
abbrev Street (p : Parameter) := Fin p.streets
structure Input (p : Parameter) where
  active : Phase → Phase
  onStreet : Agent p → Street p
  count : Street p → Int
  current : Agent p → Int
  controlled : Agent p → Bool
  threshold : ℝ
  slack : ℝ
  velocity : Agent p → ℝ
structure Plan (p : Parameter) where
  move : Agent p → Move
structure Decision (p : Parameter) extends Plan p where
  extra : Agent p → Bool
def target (j : Int) (u : Move) := j + 1 - (u.val : Int)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Decision p
  accepts := fun d => (∀ i : Phase, (d.active i).val / 3 = i.val / 3 ∧
    ∀ j : Phase, j.val / 3 = i.val / 3 → d.active i = d.active j) ∧
    0 ≤ d.slack ∧ ∀ v, 1 ≤ d.current v ∧ d.current v ≤ d.count (d.onStreet v)
  feasible := fun d x => ∀ v, ∀ u : Move, u ≠ 1 → d.controlled v = true →
    1 ≤ target (d.current v) u → target (d.current v) u ≤ d.count (d.onStreet v) →
    let relax := if u = x.move v then 0 else d.slack
    d.threshold - relax ≤ d.velocity v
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
  Raw := fun _ => WholeReference.Plan p × Bool
  accepts := fun _ => True
  feasible := fun d x => ((x.2 = true ∨ x.2 = false) ∧
    (∀ v, ∀ u : WholeReference.Move, u ≠ 1 → d.controlled v = true →
      WholeReference.Input.threshold d - (if u = x.1.move v then 0 else d.slack) ≤ d.velocity v))
  observe := fun _ x => x.1
  value := fun _ _ => 0
  sense := .min
"""
_GUARDED = _SUBMISSION.replace("d.controlled v = true →", """d.controlled v = true →
      1 ≤ WholeReference.target (d.current v) u →
      WholeReference.target (d.current v) u ≤ d.count (d.onStreet v) →""")


class SolverLaneGuardTest(unittest.TestCase):
    def test_projection_uses_no_candidate_syntax(self):
        compiled = {"observe": "(Prod.fst x)", "feasible": _SUBMISSION + "\n#exit"}
        self.assertTrue(solver_lane_guard.applicable(_REFERENCE, compiled))
        self.assertNotIn("#exit", solver_lane_guard.trial(_REFERENCE, compiled))
        self.assertFalse(solver_lane_guard.applicable(_REFERENCE, dict(compiled, observe="x")))
        self.assertFalse(solver_lane_guard.applicable(_REFERENCE.replace("u ≠ 1", "u ≠ 2"), compiled))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_lane_guard(self):
        modules = (*solver_lane_guard.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {name}\n" for name in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for sub, status, index in ((_SUBMISSION, "different", 0), (_GUARDED, "unknown", None)):
                with self.subTest(status=status):
                    compiled = {"observe": "(Prod.fst x)", "feasible": sub}
                    trial = solver_lane_guard.trial(_REFERENCE, compiled)
                    text = header + _REFERENCE + sub + trial + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, text, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
