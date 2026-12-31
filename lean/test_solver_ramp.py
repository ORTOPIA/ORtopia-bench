"""Check Ramp graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_ramp as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".upTime .downTime .coefficient .shiftFactor .downRamp .initialCommit"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    let power := fun (r : Vertex p) (i : Gen p) (t : Period p) =>
      x.intercept i t + ∑ j, ∑ s, x.coefficient i t j s * d.vertex r j (s.val : Period p)
    let old := fun r i (t : Period p) =>
      if t.val = 0 then d.initialPower i else power r i (↑(t.val-1) : Period p)
    let was := fun i (t : Period p) =>
      if t.val = 0 then bit (d.initialCommit i) else bit (x.commit i (↑(t.val-1) : Period p))
    (∀ i t, bit (x.commit i t) - was i t = bit (x.start i t) - bit (x.stop i t)) ∧
    (∀ i (t : Period p), t.val + d.upTime i ≤ p.extraPeriods+1 →
      (∑ j : Period p, if t.val ≤ j.val ∧ j.val < t.val+d.upTime i then bit (x.commit i j) else 0) ≥
        (d.upTime i:ℝ)*bit (x.start i t)) ∧
    (∀ i (t : Period p), p.extraPeriods+1 ≤ t.val + d.upTime i →
      (∑ j : Period p, if t.val ≤ j.val then bit (x.commit i j) else 0) ≥
        ((p.extraPeriods+1-t.val:Nat):ℝ)*bit (x.start i t)) ∧
    (∀ i (t : Period p), t.val + d.downTime i ≤ p.extraPeriods+1 →
      (∑ j : Period p, if t.val ≤ j.val ∧ j.val < t.val+d.downTime i then 1-bit (x.commit i j) else 0) ≥
        (d.downTime i:ℝ)*bit (x.stop i t)) ∧
    (∀ i (t : Period p), p.extraPeriods+1 ≤ t.val + d.downTime i →
      (∑ j : Period p, if t.val ≤ j.val then 1-bit (x.commit i j) else 0) ≥
        ((p.extraPeriods+1-t.val:Nat):ℝ)*bit (x.stop i t)) ∧
    (∀ r i t, d.minPower i*bit (x.commit i t) ≤ power r i t ∧
      power r i t ≤ d.maxPower i*bit (x.commit i t)) ∧
    (∀ r i t, old r i t - power r i t ≤ d.downRamp i * bit (x.commit i t) +
      d.stopRamp i * bit (x.stop i t)) ∧
    (∀ r i t, power r i t - old r i t ≤ d.upRamp i * was i t + d.startRamp i * bit (x.start i t)) ∧
    (∀ r t, (∑ i, power r i t) = ∑ j, d.vertex r j t) ∧
    (∀ r l t, let z := ∑ b, d.shiftFactor l b * ((∑ i, d.genIncidence b i * power r i t) -
        ∑ j, d.demandIncidence b j * d.vertex r j t);
      0 - d.limit l ≤ z ∧ z ≤ d.limit l) ∧
    (∀ r, x.epigraph ≥ ∑ i, ∑ t, d.generationCost i * power r i t)
  observe := fun _ x => x
  value := fun d x => (∑ i, ∑ t, (d.commitmentCost i * bit (x.commit i t) +
    d.startupCost i * bit (x.start i t))) + x.epigraph
  sense := .min
"""


class RampTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/07_energy_infrastructure"
                  / "Adaptive-Unit-Commitment-Under-Uncertain-Demand_OR(UTD-24)_2016")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0168", LEAN, folder, core)
            for label, sub, expected in (
                    ("truncated window", _SUB, "equivalent"),
                    ("missing endpoint", _SUB.replace("t.val ≤ j.val then", "t.val < j.val then"), "unknown"),
                    ("wrong ramp", _SUB.replace("d.downRamp", "d.upRamp"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
