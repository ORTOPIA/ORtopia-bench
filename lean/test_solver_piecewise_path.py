"""Check PiecewisePath graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_piecewise_path as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".online .start .fuelCost .powerBreak .costBreak "
         ".minUp .minDown .parent .terminalStorage Fin.castSucc"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    let pr := fun i => if d.parent i = none then (if d.initialOn then (1:ℝ) else 0) else
      ∑ j, if d.parent i = some j ∧ x.online j = true then (1:ℝ) else 0
    let v := fun i => if x.online i then (1:ℝ) else 0
    let u := fun i => if x.start i then (1:ℝ) else 0
    let window := fun i j (k : Nat) => (∀ A : Set (N p), i ∈ A ∧
      (∀ a b, a ∈ A ∧ d.parent b = some a → b ∈ A) → j ∈ A) ∧
      (d.period j).val ≥ (d.period i).val ∧ (d.period j).val - (d.period i).val < k
    let last := fun i => if d.parent i = none then d.initialOutput else
      ∑ j, if d.parent i = some j then x.output j else 0
    ((∀ t,0 ≤ x.ahead t) ∧ ∀ i,0 ≤ x.realtime i) ∧
    (∀ i,0 ≤ x.output i ∧ d.minOutput * v i ≤ x.output i ∧ x.output i ≤ d.maxOutput * v i) ∧
    (∀ i,u i ≤ v i ∧ u i ≤ 1-pr i ∧ u i ≥ v i - pr i) ∧
    (∀ i,x.start i = true → ∀ j,window i j d.minUp → x.online j = true) ∧
    (∀ i,pr i-v i+u i = 1 → ∀ j,window i j d.minDown → x.online j = false) ∧
    (∀ i,x.output i - last i ≤ d.delta * (d.runningRamp * pr i + d.switchingRamp * (1-pr i))) ∧
    (∀ i,last i - x.output i ≤ d.delta * (d.runningRamp * v i + d.switchingRamp * (1-v i))) ∧
    (∀ i,0 ≤ x.charge i ∧ x.charge i ≤ d.maxCharge) ∧
    (∀ i,0 ≤ x.discharge i ∧ x.discharge i ≤ d.maxDischarge) ∧
    (∀ i,x.storage i = (if d.parent i = none then 0 else
      ∑ j, if d.parent i = some j then x.storage j else 0) +
      d.delta * (d.chargeEfficiency * x.charge i - x.discharge i / d.dischargeEfficiency)) ∧
    (∀ i,d.minStorage ≤ x.storage i ∧ x.storage i ≤ d.maxStorage) ∧
    (∀ i,¬ (∃ j,d.parent j = some i) → ∀ b,d.terminalStorage = some b → b ≤ x.storage i) ∧
    (∀ i,x.ahead (d.period i) + x.realtime i = x.output i + d.wind i - x.charge i + x.discharge i) ∧
    (∀ i,0 ≤ x.fuelCost i ∧ ∃ m : Fin p.segments,
      let lo := d.powerBreak m.castSucc
      let hi := d.powerBreak m.succ
      let a := d.costBreak m.castSucc
      let b := d.costBreak m.succ
      lo ≤ x.output i ∧ x.output i ≤ hi ∧
      (x.output i = d.powerBreak (Fin.last p.segments) → m.val + 1 = p.segments) ∧
      x.fuelCost i = a + (b-a)/(hi-lo)*(x.output i-lo))
  observe := fun _ x => x
  value := fun d x =>
    let pr := fun i => if d.parent i = none then (if d.initialOn then (1:ℝ) else 0) else
      ∑ j, if d.parent i = some j ∧ x.online j = true then (1:ℝ) else 0
    (∑ t,d.delta * d.aheadPrice t * x.ahead t) + ∑ i,
      let start : ℝ := if x.start i then 1 else 0
      let now : ℝ := if x.online i then 1 else 0
      d.probability i * (d.delta * d.realtimePrice i * x.realtime i - d.startup * start -
        d.shutdown * (pr i - now + start) - x.fuelCost i -
        d.delta * (d.chargeCost * x.charge i + d.dischargeCost * x.discharge i))
  sense := .max
"""


class PiecewisePathTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/07_energy_infrastructure"
                  / "Electricity-Market-Generation-And-Storage_IJOC(UTD-24)_2022")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0013", LEAN, folder, core)
            for label, sub, expected in (
                    ("commitment", _SUB, "equivalent"),
                    ("extra charge", _SUB.replace("d.maxCharge", "d.maxCharge + 1"), "unknown"),
                    ("startup fee", _SUB.replace("d.startup *", "(d.startup + 1) *"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
