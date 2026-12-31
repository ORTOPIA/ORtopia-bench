"""Check Tree graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_tree as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": ".parent .conditionalProb List .inventory .capacity "
         ".production .shipment .activated Prod.snd"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × (N p → ℝ)
  accepts := fun _ => True
  feasible := fun d z =>
    let x := z.1
    let w := z.2
    (∀ n, w n ≥ 0 ∧ w n ≤ 1 ∧ (d.parent n = none → w n = 1) ∧
      ∀ a, d.parent n = some a → w n = w a * d.conditionalProb n) ∧
    (∀ n, (∀ j, 0 ≤ x.production n j ∧ 0 ≤ x.inventory n j ∧ 0 ≤ x.capacity n j) ∧
      (∀ i, 0 ≤ x.shortage n i ∧ ∀ j, 0 ≤ x.shipment n i j)) ∧
    (∀ n l, x.activated n l = true ∨ x.activated n l = false) ∧
    (∀ f : N p → List (N p), (∀ n, (d.parent n = none → f n = [n]) ∧
      ∀ a, d.parent n = some a → f n = f a ++ [n]) →
      ∀ n m, f n = f m → x.production n = x.production m ∧ x.shipment n = x.shipment m ∧
        x.shortage n = x.shortage m ∧ x.inventory n = x.inventory m ∧
        x.capacity n = x.capacity m ∧ x.activated n = x.activated m) ∧
    (∀ n, d.parent n = none → ∀ j,
      x.inventory n j = d.initialStock j + x.production n j - ∑ i, x.shipment n i j) ∧
    (∀ n, d.parent n = none → ∀ j, x.capacity n j = d.initialCapacity j) ∧
    (∀ n a, d.parent n = some a → ∀ j,
      x.inventory n j = x.inventory a j + x.production n j - ∑ i, x.shipment n i j) ∧
    (∀ n a, d.parent n = some a → ∀ j,
      x.capacity n j = x.capacity a j + ∑ l, d.expansion j l * (if x.activated a l then 1 else 0)) ∧
    (∀ n j, x.production n j ≤ x.capacity n j) ∧
    (∀ n i, (∑ j, x.shipment n i j) + x.shortage n i ≥ d.demand n i) ∧
    (∀ n, (∑ l, if x.activated n l then (1:Nat) else 0) ≤ 1) ∧
    (∀ n a, d.parent n = some a → ∀ l, x.activated a l = true → x.activated n l = true)
  observe := fun _ z => z.1
  value := fun d z =>
    let x := z.1
    ∑ n, z.2 n * ((∑ j, d.holding j * x.inventory n j) +
      (∑ j, d.productionCost n j * x.production n j) +
      (∑ i, ∑ j, d.freight n i j * x.shipment n i j) +
      (∑ i, d.shortageCost i * x.shortage n i) +
      (∑ l, d.activateCost l * (if x.activated n l then 1 else 0)))
  sense := .min
"""


class TreeTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/10_emergency_response"
                  / "Hurricane-Relief-Supply-Planning_MSOM(UTD-24)_2026")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0009", LEAN, folder, core)
            for label, sub, expected in (
                    ("tree transfer", _SUB, "equivalent"),
                    ("incorrect root probability", _SUB.replace("w n = 1", "w n = 0"), "unknown"),
                    ("incorrect cost", _SUB.replace("z.2 n *", "(z.2 n + 1) *"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
