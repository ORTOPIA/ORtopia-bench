"""Check Staffing graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_staff as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".regular .onCall .priority .eligible",
         "value": "sSup sInf .calledFee .idleCallFee .deviation .highOffset .lowOffset"}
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
    (∀ i s, (if x.regular i s then (1:ℝ) else 0) ≤ (if d.available i then (1:ℝ) else 0) * (if d.eligible i s then (1:ℝ) else 0)) ∧
    (∀ i, (if x.onCall i then (1:ℝ) else 0) ≤ (if d.available i then (1:ℝ) else 0)) ∧
    (∀ i, (if x.onCall i then (1:ℝ) else 0) ≤ ∑ s, (if d.eligible i s then (1:ℝ) else 0)) ∧
    (∀ i, (∑ s, (if x.regular i s then (1:ℝ) else 0)) + (if x.onCall i then (1:ℝ) else 0) ≤ 1) ∧
    (∀ i j, (if x.onCall j then (1:ℝ) else 0) ≤ (if x.onCall i then (1:ℝ) else 0) + (1 - (if d.priority i j then (1:ℝ) else 0)))
  observe := fun _ x => x
  value := fun d x =>
    let ok := fun n : Demand p => ∃ f : S p → ℝ, (∀ s,
      (n s:ℝ) = d.forecast s + d.deviation s * f s ∧ |f s| ≤ 1) ∧ (∑ s, |f s|) ≤ d.budget
    let assign := fun q : Call p => (∀ i, (∑ s, (if q i s then (1:ℝ) else 0)) ≤ (if x.onCall i then (1:ℝ) else 0)) ∧
      ∀ i j s, (if q j s then (1:ℝ) else 0) ≤ (if q i s then (1:ℝ) else 0) + (1 - (if d.priority i j then (1:ℝ) else 0))
    sSup {v : ℝ | ∃ n : Demand p, ok n ∧ v =
      sInf {u : ℝ | ∃ q : Call p, assign q ∧ u =
        d.calledFee * (∑ i, ∑ s, (if q i s then (1:ℝ) else 0)) +
        d.idleCallFee * (∑ i, ((if x.onCall i then (1:ℝ) else 0) - ∑ s, (if q i s then (1:ℝ) else 0))) +
        sSup {z : ℝ | ∃ b : Bill p, (∀ s, d.lowSlope * (n s:ℝ) + d.lowOffset s ≤ b s ∧
          b s ≤ d.highSlope * (n s:ℝ) + d.highOffset s) ∧ z =
          ∑ s, let w := d.regularHours * (∑ i, (if x.regular i s then (1:ℝ) else 0)) + d.callHours * (∑ i, (if q i s then (1:ℝ) else 0))
               d.overtime * max (b s - w) 0 + d.idleTime * max (w - b s) 0}}}
  sense := .min
"""


class StaffingTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/09_healthcare"
                  / "Multi-Hospital-Anesthesiologist-Staffing_OR(UTD-24)_2026")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0025", LEAN, folder, core)
            for label, sub, expected in (
                    ("attained extrema", _SUB, "equivalent"),
                    ("minimized bills", _SUB.replace("sSup {z", "sInf {z"), "unknown"),
                    ("changed fee", _SUB.replace("d.calledFee *", "(d.calledFee + 1) *"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
