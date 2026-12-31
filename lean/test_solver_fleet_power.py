"""Positive and perturbed fleet schedules with implicit loop constraints."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_fleet_power as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_ALIASES = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
"""
_SUB = """
open scoped BigOperators
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    let ok := fun i j => d.role i ≠ 1 ∧ d.role j ≠ 0 ∧ i ≠ j
    let bin := fun a : ℝ => a = 0 ∨ a = 1
    let incoming := fun i k => ∑ j, x.arc j i k
    let outgoing := fun i k => ∑ j, x.arc i j k
    let active := fun i t k => x.charge i t k + x.sell i t k
    let shift := d.delta * (p.period:ℝ)
    let charged := fun i k => if d.role i = 2 then 0 else
      d.delta * ∑ t, (x.charge i t k - x.sell i t k)
    (∀ i j k, if ok i j then bin (x.arc i j k) else x.arc i j k = 0) ∧
    (∀ i t k, if d.role i = 2 then x.charge i t k = 0 ∧ x.sell i t k = 0
      else bin (x.charge i t k) ∧ bin (x.sell i t k)) ∧
    (∀ i, d.role i = 2 → (∑ k, outgoing i k) = 1) ∧
    (∀ k i, d.role i = 2 ∨ d.role i = 3 → incoming i k = outgoing i k) ∧
    (∀ k i, d.role i = 0 → outgoing i k = 1) ∧
    (∀ k i, d.role i = 1 → incoming i k = 1) ∧
    (∀ k i, d.role i = 3 → incoming i k ≤ 1) ∧
    (∀ k i t, d.role i = 3 → active i t k ≤ incoming i k) ∧
    (∀ k i t, d.role i ≠ 2 → active i t k ≤ 1) ∧
    (∀ i k, 0 ≤ x.arrival i k ∧ d.early i ≤ x.arrival i k ∧ x.arrival i k ≤ d.late i) ∧
    (∀ i k, d.role i = 0 → x.arrival i k = 0) ∧
    (∀ k i j, ok i j →
      x.arrival i k + (d.travel i j + d.svc i)*x.arc i j k - shift*(1-x.arc i j k) ≤ x.arrival j k) ∧
    (∀ k i j (t : Fin p.period), (d.role i = 3 ∨ d.role i = 0) ∧ d.role j ≠ 0 ∧ i ≠ j →
      ((t.val:ℝ)+1)*d.delta*active i t k + d.travel i j*x.arc i j k - shift*(1-x.arc i j k) ≤ x.arrival j k) ∧
    (∀ k i (t : Fin p.period), d.role i = 3 ∨ d.role i = 1 →
      x.arrival i k - t.val*d.delta ≤ shift*(1-x.charge i t k-x.sell i t k)) ∧
    (∀ i k, 0 ≤ x.soc i k ∧ x.soc i k ≤ d.batt) ∧
    (∀ i k, 0 ≤ x.cargo i k ∧ x.cargo i k ≤ d.cargoCap) ∧
    (∀ i k, d.role i = 0 → x.soc i k = d.batt ∧ x.cargo i k = d.cargoCap) ∧
    (∀ k i j, ok i j → x.arc i j k = 1 →
      x.soc j k = x.soc i k + charged i k - d.energy i j ∧ x.cargo j k = x.cargo i k - d.qty i) ∧
    (∀ k i j, ok i j → x.soc j k ≤
      x.soc i k + charged i k - d.energy i j*x.arc i j k + d.batt*(1-x.arc i j k)) ∧
    (∀ k i j, ok i j → x.cargo j k ≤ x.cargo i k - d.qty i*x.arc i j k + d.cargoCap*(1-x.arc i j k)) ∧
    (∀ k i, d.role i = 3 → x.soc i k ≤ d.batt*incoming i k) ∧
    (∀ k i, d.role i ≠ 2 → d.delta*(∑ t, x.charge i t k) ≤ d.batt - x.soc i k ∧
      d.delta*(∑ t, x.sell i t k) ≤ x.soc i k) ∧
    ∀ k i (t : Fin p.period), d.role i ≠ 2 →
      let level := x.soc i k + d.delta*(∑ u : Fin p.period,
        if u.val ≤ t.val then x.charge i u k - x.sell i u k else 0)
      0 ≤ level ∧ level ≤ d.batt
  observe := fun _ x => x
  value := fun d x =>
    let scale := d.physical / d.batt
    (∑ k, ∑ i, if d.role i ≠ 2 then ∑ t, d.delta*scale *
      (d.priceBuy t * x.charge i t k - d.priceSell t * x.sell i t k) else 0) +
    scale*d.night*(∑ k, ∑ i, if d.role i = 1 then
      d.batt - x.soc i k - d.delta * ∑ t, (x.charge i t k - x.sell i t k) else 0)
  sense := .min
"""
_HINT = {"raw_type": "(GPlan p)", "observe": "x", "feasible": _SUB}
_LOOP = _SUB.replace(" ∧ i ≠ j", "")
_PRICE = _SUB.replace("scale*d.night", "scale*(d.night + 1)")


class FleetPowerTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_power_semantics(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery"
                  / "Electric-Delivery-Charging-Discharging_TRC_2021")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="x.1")))
        self.assertFalse(strategy.applicable(ref.replace("def noLoop ", "def other "), _HINT))
        prefix = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        prefix += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        proof = strategy.source(ref, _HINT)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0363", LEAN, folder, core)
            for label, sub, expected in (
                    ("equivalent", _SUB, "equivalent"),
                    ("loop allowed", _LOOP, "unknown"),
                    ("night surcharge", _PRICE, "unknown")):
                with self.subTest(label=label), proof_limits.proof_window(), proof_limits.attempt_window(45):
                    src = solver_search._header(prefix + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
