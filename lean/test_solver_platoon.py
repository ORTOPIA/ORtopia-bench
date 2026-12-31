"""Check Platoon graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_platoon as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".actualState .disturbanceGain .sentSliding .beta .current",
         "value": "Real.sqrt abs .force .sliding"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

private def trajectory {p : Parameter} (d : Input p) (u : Plan p) (t : Date p) (i : Fin 2) :=
  if i = 0 then
    d.current 0 + d.dt*(t.val:ℝ)*d.current 1 +
      d.dt*d.dt*(∑ j : Step p, if j.val < t.val then ((t.val:ℝ)-1-j.val)*u j else 0)
  else d.current 1 + d.dt*(∑ j : Step p, if j.val < t.val then u j else 0)

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d u =>
    let y := trajectory d u
    let err := fun t : Date p =>
      (∑ j ∈ d.incoming d.vehicle, (y t 0 - d.received j t 0 +
        ((d.vehicle.val:ℝ)-j.val)*(d.baseGap+d.headway*y t 1))) / (d.incoming d.vehicle).card
    let signal := fun t : Date p =>
      (d.beta^d.vehicle.val / d.beta^d.nearest.val)*d.sentSliding d.nearest t -
        (err t + d.gain*d.dt*((∑ j, d.previous j)+(∑ j : Date p, if j.val ≤ t.val then err j else 0)))
    (∀ t : Date p, t.val = p.horizon → signal t = 0) ∧
    (∀ t z, z ∈ d.tube → (fun i => y t i + z i) ∈ d.actualState) ∧
    (∀ t z, z ∈ d.tube → ∀ e : ℝ, d.lowDist ≤ e ∧ e ≤ d.highDist →
      u t + (∑ i, d.feedback i*z i)+d.disturbanceGain*e ∈ d.actualInput)
  observe := fun _ u => u
  value := fun d u =>
    let y := trajectory d u
    let err := fun t : Date p =>
      (∑ j ∈ d.incoming d.vehicle, (y t 0 - d.received j t 0 +
        ((d.vehicle.val:ℝ)-j.val)*(d.baseGap+d.headway*y t 1))) / (d.incoming d.vehicle).card
    let signal := fun t : Date p =>
      (d.beta^d.vehicle.val / d.beta^d.nearest.val)*d.sentSliding d.nearest t -
        (err t + d.gain*d.dt*((∑ j, d.previous j)+(∑ j : Date p, if j.val ≤ t.val then err j else 0)))
    (∑ t : Date p, if t.val < p.horizon then Real.sqrt d.sliding * |signal t| else 0) +
    (∑ t, Real.sqrt d.force * |u t|) +
    (∑ t : Date p, if t.val < p.horizon then
      Real.sqrt (quad d.weight (fun i => y t i - d.received d.vehicle t i)) else 0)
  sense := .min
"""


class PlatoonTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/03b_road_planning_vehicle_control"
                  / "Distributed-Predictive-Control-And-Platoon-String-Stability_TRE_2025")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0482", LEAN, folder, core)
            for label, sub, expected in (
                    ("integrated control", _SUB, "equivalent"),
                    ("lag off by one", _SUB.replace("-1-j.val", "-j.val"), "unknown"),
                    ("terminal charge", _SUB.replace("if t.val < p.horizon", "if t.val ≤ p.horizon"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
