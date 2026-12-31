"""Check Startup graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_startup as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)",
         "feasible": "Prod.snd .initialPower .startupCost .minUp .minDown .shutdownRamp"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
private def b (z : Bool) : ℝ := if z then 1 else 0

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × (UnitId p → Period p → ℝ)
  accepts := fun _ => True
  feasible := fun d a =>
    let x := a.1
    (∀ i (t : Period p), t.val = 0 →
      b (x.startup i t) - b (x.shutdown i t) = b (x.committed i t) - b (d.initiallyOn i)) ∧
    (∀ i (t u : Period p), t.val = u.val+1 →
      b (x.startup i t) - b (x.shutdown i t) = b (x.committed i t) - b (x.committed i u)) ∧
    (∀ i (t : Period p), d.minUp i ≤ t.val+1 →
      (∑ h : Period p, if h.val ≤ t.val ∧ t.val-h.val < d.minUp i then b (x.startup i h) else 0)
      ≤ b (x.committed i t)) ∧
    (∀ i (t : Period p), d.minDown i ≤ t.val+1 →
      (∑ h : Period p, if h.val ≤ t.val ∧ t.val-h.val < d.minDown i then b (x.shutdown i h) else 0)
      ≤ 1-b (x.committed i t)) ∧
    (∀ i (t : Period p), t.val = 0 → x.generated i t - d.initialPower i ≤
      d.rampUp i * b (d.initiallyOn i) + d.startupRamp i * b (x.startup i t)) ∧
    (∀ i (t u : Period p), t.val = u.val+1 → x.generated i t - x.generated i u ≤
      d.rampUp i * b (x.committed i u) + d.startupRamp i * b (x.startup i t)) ∧
    (∀ i (t : Period p), t.val = 0 → d.initialPower i - x.generated i t ≤
      d.rampDown i * b (x.committed i t) + d.shutdownRamp i * b (x.shutdown i t)) ∧
    (∀ i (t u : Period p), t.val = u.val+1 → x.generated i u - x.generated i t ≤
      d.rampDown i * b (x.committed i t) + d.shutdownRamp i * b (x.shutdown i t)) ∧
    (∀ i t, 0 ≤ x.generated i t ∧ 0 ≤ x.available i t ∧
      d.minPower i * b (x.committed i t) ≤ x.generated i t ∧
      x.generated i t ≤ x.available i t ∧ x.available i t ≤ d.maxPower i * b (x.committed i t)) ∧
    (∀ t, (∑ i, x.generated i t) ≥ d.load t) ∧
    (∀ t, (∑ i, x.available i t) ≥ d.load t + d.reserve t) ∧
    (∀ i t, a.2 i t ≥ 0) ∧
    (∀ i (t : Period p) (k : Nat), 1 ≤ k ∧ k ≤ t.val → a.2 i t ≥
      d.startupCost i k * (b (x.committed i t) -
        ∑ h : Period p, if h.val < t.val ∧ t.val-h.val ≤ k then b (x.committed i h) else 0))
  observe := fun _ a => a.1
  value := fun d a => ∑ i, ∑ t, (d.fixedCost i * b (a.1.committed i t) +
    d.generationCost i * a.1.generated i t + a.2 i t)
  sense := .min
"""


class StartupTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/07_energy_infrastructure"
                  / "Multi-Generator-Commitment-And-Reserves_OR(UTD-24)_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0069", LEAN, folder, core)
            for label, sub, expected in (
                    ("arbitrary fee", _SUB, "equivalent"),
                    ("exclude left edge", _SUB.replace("t.val-h.val ≤ k", "t.val-h.val < k"), "unknown"),
                    ("ignore fee", _SUB.replace("+ a.2 i t)", "+ 0)"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
