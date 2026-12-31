"""A projected response must preserve every interval guard and baseline."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_dynamics as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "List.foldr List.foldr ∑ ^", "value": "∑ ^"}
_CLOSED = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

def response {p : Parameter} (d : Input p) (u : Plan p) (t : Period p) :=
  let a := 1 - 2/d.relaxation
  a^(t.val+1)*d.speed + 2/d.relaxation *
    ∑ i : Period p, if i.val ≤ t.val then a^(t.val-i.val)*u i else 0
def distance {p : Parameter} (d : Input p) (f : Period p → ℝ) (t : Period p) :=
  d.position + 2*(d.speed + ∑ i : Period p, if i.val < t.val then f i else 0)
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d u =>
    let q := response d u
    let x := distance d q
    let check := fun (t : Period p) (xs : List (ℝ × ℝ)) (c : ℝ) =>
      xs.foldr (fun s z => z ∧ (s.1 < x t ∧ x t < s.2 → q t = c)) True
    (∀ t : Period p, t.val = 0 → 0 ≤ u t ∧ u t ≤ min d.limit d.bottleneck) ∧
    (∀ t : Period p, t.val = p.extraSteps+5-1 →
      q t = 0 ∧ |d.reference t - x t| < d.tolerance) ∧
    (∀ t i j, check t (d.jam t i j) 0) ∧
    (∀ t i j, check t (d.discharge t i j) (d.critical i))
  observe := fun _ x => x
  value := fun d u =>
    let ref := distance d (fun i => (1-2/d.relaxation)^(i.val+1)*d.speed)
    let x := distance d (response d u)
    (∑ t, (1/2:ℝ) * (d.track t * (d.reference t-x t)^2 + d.inputWeight t * (u t)^2)) -
    (∑ t, (1/2:ℝ) * (d.track t * (d.reference t-ref t)^2))
  sense := .min
"""


class DynamicsTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_trajectory(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/03b_road_planning_vehicle_control"
                  / "Chance-Constrained-Public-Transport-Trajectory-Planning_TRB_2020")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="(Prod.fst x)")))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, feasible="True")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        proof = strategy.source(ref, dict(_HINT, feasible=_HINT["feasible"] + "\n#exit"))
        self.assertNotIn("#exit", proof)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0476", LEAN, folder, core)
            for name, sub, expected in (
                ("closed form", _CLOSED, "equivalent"),
                ("all-step bound", _CLOSED.replace("t.val = 0 → ", ""), "unknown"),
                ("wrong baseline", _CLOSED.replace("d.reference t-ref t", "d.reference t-x t"), "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
