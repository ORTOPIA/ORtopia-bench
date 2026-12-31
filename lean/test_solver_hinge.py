"""Check Hinge graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_hinge as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": "Prod.snd .excess .coefficient .score max min"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

private def b (x : Bool) : ℝ := if x then 1 else 0
private def inRow {p : GParam} (f : Arc p → Bool) (i : I p) :=
  b (f (.inl i)) + ∑ q : CustomerPair p, if q.val.2 = i then b (f (.inr (.inl q))) else 0
private def outRow {p : GParam} (f : Arc p → Bool) (i : I p) :=
  (∑ q : CustomerPair p, if q.val.1 = i then b (f (.inr (.inl q))) else 0) +
    ∑ l : D p, b (f (.inr (.inr (i,l))))
private def endRow {p : GParam} (f : Arc p → Bool) (l : D p) :=
  ∑ i : I p, b (f (.inr (.inr (i,l))))

def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => Plan p × (D p → T p → Bool)
  accepts := fun _ => True
  feasible := fun d a =>
    let x := a.1
    (∀ i, inRow x.selected i = 1) ∧
    (∀ i, outRow x.selected i = 1) ∧
    (∑ i, b (x.selected (.inl i))) = (∑ l, endRow x.selected l) ∧
    (∀ l, endRow x.selected l ≤ 1) ∧
    (∀ l, (∑ i, b (x.belongs l (.inl i))) = endRow x.selected l) ∧
    (∀ l, endRow (x.belongs l) l = endRow x.selected l) ∧
    (∀ i l, inRow (x.belongs l) i = outRow (x.belongs l) i) ∧
    (∀ a l, x.belongs l a → x.selected a) ∧
    (∀ s : Finset (I p), 2 ≤ s.card →
      (∑ q : CustomerPair p, if q.val.1 ∈ s ∧ q.val.2 ∉ s ∧ x.selected (.inr (.inl q))
        then (1:ℝ) else 0) + (∑ i ∈ s, ∑ l : D p, b (x.selected (.inr (.inr (i,l))))) ≥
          (∑ i ∈ s, d.demand i) / d.capacity) ∧
    (∀ l k : D p, k.val = l.val + 1 → (∑ a, b (x.belongs k a)) ≤ ∑ a, b (x.belongs l a)) ∧
    (∀ l t, x.score l t = (∑ a, d.coefficient t a * b (x.belongs l a)) + d.intercept t - d.threshold) ∧
    (∀ l t, x.excess l t ≥ 0) ∧
    (∀ l t, let u := d.intercept t - d.threshold + ∑ a, max (d.coefficient t a) 0
            let v := d.intercept t - d.threshold + ∑ a, min (d.coefficient t a) 0
            let z := b (a.2 l t)
            x.excess l t ≥ x.score l t ∧ x.excess l t ≤ max u 0 * z ∧
              x.excess l t ≤ x.score l t + max (-v) 0 * (1-z)) ∧
    (∀ l, x.risk l ≥ d.scale / ((p.scores:ℝ)+1) * (∑ t, x.excess l t))
  observe := fun _ x => x.1
  value := fun _ x => ∑ l, x.1.risk l
  sense := .min
"""


class HingeTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery"
                  / "Risk-Aware-Vehicle-Routing_MSOM(UTD-24)_2026")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0084", LEAN, folder, core)
            for label, sub, expected in (
                    ("eliminate indicator", _SUB, "equivalent"),
                    ("insufficient bound", _SUB.replace("max u 0 * z", "max u 0 * z / 2"), "unknown"),
                    ("reversed crossing", _SUB.replace("q.val.2 ∉ s", "q.val.2 ∈ s"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
