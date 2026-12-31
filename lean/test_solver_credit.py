"""Guard checks at a zero-profit all-credit retailer response."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_credit as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_ALIASES = """
open TradeCreditEconomicResponse MeasureTheory
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue := WholeReference.Value
"""
_RULE = """
def submitted (p : GParam) : ModelJudge.Model Input Plan ℝ where
  Raw := fun _ => Plan
  accepts := fun _ => True
  feasible := fun d x =>
    let w := x.prices
    let prob := fun z => (d.demand (Set.Ioi z)).toReal
    let debt := fun z => (1-d.bankLoss)*(∫ t in Set.Icc 0 z, t * d.density t) + z*prob z
    let possible := fun y : Plan =>
      let r := y.response
      let c := r.cashQuantity
      let b := r.bankThreshold
      let owed := max (w.cash*c-d.cash) 0
      r.quantity ≥ 0 ∧ c ≥ 0 ∧ c ≤ r.quantity ∧ b ≥ 0 ∧ debt b = owed ∧
      (∀ u, u ≥ 0 ∧ debt u = owed → b ≤ u) ∧
      (owed = 0 → b = 0) ∧ (∀ z, (∀ u, u ≥ 0 → debt u ≤ z) → owed ≤ z) ∧
      r.totalThreshold = b + w.credit*(r.quantity-c) ∧ r.totalThreshold ≤ r.quantity
    let gain := fun y : Plan =>
      (∫ z in Set.Icc y.response.totalThreshold y.response.quantity, prob z) -
        min (w.cash*y.response.cashQuantity) d.cash
    (d.cost ≤ w.cash ∧ w.cash ≤ w.credit ∧ w.credit ≤ 1) ∧ possible x ∧
      ∀ y, possible y → gain x ≥ gain y
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .max
"""
_HINT = {"raw_type": "(GPlan p)", "observe": "x", "feasible": _RULE}


class CreditTests(unittest.TestCase):
    def test_scope_and_isolation(self):
        wrapper = "abbrev Plan (_ : Parameter) := Credit.Plan\ndef model := Credit.model .uniformDescription"
        self.assertTrue(strategy.applicable(wrapper, _HINT))
        self.assertFalse(strategy.applicable(wrapper, dict(_HINT, observe="x.1")))
        self.assertFalse(strategy.applicable(wrapper, dict(_HINT, feasible=_RULE.replace(".bankLoss", ".loss"))))
        self.assertFalse(strategy.applicable(wrapper.replace("uniformDescription", "generalIFR"), _HINT))
        proof = strategy.source(wrapper, dict(_HINT, feasible=_RULE + "\n#exit"))
        self.assertIn("open Credit", proof)
        self.assertNotIn("#exit", proof)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_cash_guard(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/08_finance_business"
                  / "Trade-Credit-And-Inventory-Financing_MS(UTD-24)_2018")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        proof = strategy.source(ref, _HINT)
        guarded = _RULE.replace("c ≥ 0 ∧", "c ≥ 0 ∧ (w.cash*c < d.cash → r.quantity = c) ∧")
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0440", LEAN, folder, core)
            for name, sub, expected in (
                ("no guard", _RULE, "different"),
                ("cash guard", guarded, "unknown"),
                ("identity", "def submitted := WholeReference.model\n", "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window(), proof_limits.attempt_window(45):
                    src = solver_search._header(header + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
