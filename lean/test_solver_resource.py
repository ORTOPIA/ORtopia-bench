"""Check ResourceOrder graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_resource as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": "Prod.snd .assignedRoom .assignedStaff .precedes .sequenceM"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
private def pairRows {n m} (a : Fin n → Fin m) (u : Fin m → Fin n → Fin n → Bool) :=
  ∀ b i j, i < j →
    let x : ℝ := if a i = b then 1 else 0
    let y : ℝ := if a j = b then 1 else 0
    let z := bit (u b i j) + bit (u b j i)
    z ≥ x+y-1 ∧ z ≤ x ∧ z ≤ y

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × (Staff p → Op p → Op p → Bool) × (Room p → Op p → Op p → Bool)
  accepts := fun _ => True
  feasible := fun d t =>
    let x := t.1
    let u := t.2.1
    let v := t.2.2
    (∀ i, 0 ≤ x.scheduled i) ∧ (∀ n i, 0 ≤ x.actual n i) ∧
    (∀ n a, 0 ≤ x.staffOvertime n a) ∧ (∀ n r, 0 ≤ x.roomOvertime n r) ∧
    (∀ i, x.precedes i i = false ∧ (∀ a, u a i i = false) ∧ (∀ r, v r i i = false)) ∧
    (∀ i, (∑ a, if x.assignedStaff i = a then (1:ℝ) else 0) = 1) ∧
    (∀ i, (∑ r, if x.assignedRoom i = r then (1:ℝ) else 0) = 1) ∧
    (∀ i r, x.assignedRoom i = r → x.openRoom r = true) ∧
    (∀ i a, (if x.assignedStaff i = a then 1 else 0) ≤ bit (d.regular a) + bit (x.call a)) ∧
    (∀ a, x.call a = true → d.onCall a = true) ∧
    (∀ i a, x.assignedStaff i = a → d.staffEligible i a = true) ∧
    (∀ i r, x.assignedRoom i = r → d.roomEligible i r = true) ∧
    (∀ i a, x.scheduled i ≥ d.shiftStart a - d.assignmentM *
      (1 - if x.assignedStaff i = a then 1 else 0)) ∧
    (∀ i j, i < j → bit (x.precedes i j) + bit (x.precedes j i) ≤ 1) ∧
    (∀ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k →
      bit (x.precedes i k) ≥ bit (x.precedes i j) + bit (x.precedes j k) - 1) ∧
    pairRows x.assignedStaff u ∧ pairRows x.assignedRoom v ∧
    (∀ a r i j, i ≠ j → (u a i j = true → x.precedes i j = true) ∧
      (v r i j = true → x.precedes i j = true)) ∧
    (∀ a r i j, i ≠ j → bit (u a i j) ≥ bit (v r i j) +
      (if x.assignedStaff i = a then 1 else 0) + (if x.assignedStaff j = a then 1 else 0) - 2) ∧
    (∀ a r i j, i ≠ j → bit (v r i j) ≥ bit (u a i j) +
      (if x.assignedRoom i = r then 1 else 0) + (if x.assignedRoom j = r then 1 else 0) - 2) ∧
    (∀ i j n, i ≠ j → x.actual n j ≥ x.actual n i + d.duration n i -
      d.sequenceM * (1-bit (x.precedes i j))) ∧
    (∀ i n, x.actual n i ≥ x.scheduled i) ∧
    (∀ i a n, x.staffOvertime n a ≥ x.actual n i + d.duration n i - d.shiftEnd a -
      d.staffM * ((1 - if x.assignedStaff i = a then 1 else 0) + bit (x.call a))) ∧
    (∀ i r n, x.roomOvertime n r ≥ x.actual n i + d.duration n i - d.roomEnd -
      d.roomM * (1 - if x.assignedRoom i = r then 1 else 0))
  observe := fun _ t => t.1
  value := fun d t =>
    let x := t.1
    (∑ r, d.roomOpenCost r * bit (x.openRoom r)) + (∑ a, d.callCost a * bit (x.call a)) +
    1 / ((p.extraSamples+1 : Nat):ℝ) * (∑ n, ((∑ a, d.staffOvertimeCost a * x.staffOvertime n a) +
      ∑ r, d.roomOvertimeCost r * x.roomOvertime n r))
  sense := .min
"""


class ResourceOrderTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/09_healthcare"
                  / "Surgery-Scheduling-With-Expected-Overtime-Costs_OR(UTD-24)_2017")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0181", LEAN, folder, core)
            for label, sub, expected in (
                    ("reconstruct orders", _SUB, "equivalent"),
                    ("excessive lower bound", _SUB.replace("z ≥ x+y-1", "z ≥ x+y"), "unknown"),
                    ("wrong sample count", _SUB.replace("p.extraSamples+1", "p.extraSamples+2"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
