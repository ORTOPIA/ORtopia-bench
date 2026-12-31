"""Check Lag graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_lag as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "∑ .recordedControl .recordedOutput .copied .acceleration",
         "value": "∑ .acceleration .pastOutput"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

private def shifted {n m : Nat} (a : Fin n → ℝ) (g : Fin m → ℝ) (r : Nat) :=
  ∑ c : Fin m, (∑ k : Fin n, if k.val = c.val + r then a k else 0) * g c

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i c, x.copied i c = x.coefficient i c) ∧
    (∀ i (t : F p), shifted (d.recordedControl i) (x.coefficient i) (p.past+t.val) = x.acceleration i t) ∧
    (∀ i (t : F p), shifted (fun k => d.recordedOutput i k (Fin.last _)) (x.coefficient i)
      (p.past+t.val) = x.spacingError i t) ∧
    (∀ i (t : H p), shifted (d.recordedControl i) (x.coefficient i) t.val = d.pastControl i t) ∧
    (∀ i (t : H p), shifted (d.recordedReference i) (x.coefficient i) t.val = d.pastReference i t) ∧
    (∀ (i : I p) (t : F p), i.val = 0 →
      shifted (d.recordedReference i) (x.coefficient i) (p.past+t.val) = 0) ∧
    (∀ (i j : I p) (t : F p), j.val = i.val + 1 →
      shifted (d.recordedReference j) (x.coefficient j) (p.past+t.val) =
      shifted (fun k => d.recordedOutput i k (Fin.last (p.followers i)).castSucc)
        (x.copied i) (p.past+t.val)) ∧
    (∀ i t, d.accelLow ≤ x.acceleration i t ∧ x.acceleration i t ≤ d.accelHigh) ∧
    (∀ i t, d.spacingLow-d.equilibriumSpacing ≤ x.spacingError i t ∧
      x.spacingError i t ≤ d.spacingHigh-d.equilibriumSpacing)
  observe := fun _ x => x
  value := fun d x => ∑ i, (
    (∑ t : F p, ((∑ y : Y p i, (if y.val = p.followers i + 1 then d.spaceWeight else d.speedWeight) *
      (shifted (fun k => d.recordedOutput i k y) (x.coefficient i) (p.past+t.val))^2) +
      d.accelWeight * (x.acceleration i t)^2)) +
    d.coefficientWeight i * (∑ c, (x.coefficient i c)^2) +
    d.mismatchWeight i * (∑ t : H p, ∑ y : Y p i,
      (shifted (fun k => d.recordedOutput i k y) (x.coefficient i) t.val-d.pastOutput i t y)^2))
  sense := .min
"""


class LagTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/03b_road_planning_vehicle_control"
                  / "Mixed-Traffic-Speed-And-Spacing-Control_TRC_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0442", LEAN, folder, core)
            for label, sub, expected in (
                    ("padded sample", _SUB, "equivalent"),
                    ("shifted sample", _SUB.replace("c.val + r", "c.val + r + 1"), "unknown"),
                    ("wrong penalty", _SUB.replace("d.accelWeight *", "d.speedWeight *"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
