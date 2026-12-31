"""Check Access graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_access as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": ".excessRiders .between .deadline .carried sSup Prod.snd"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × (K p → R p → Bool)
  accepts := fun _ => True
  feasible := fun d t =>
    let x := t.1
    let z := t.2
    let m := sSup {v : ℝ | ∃ i, v = d.deadline i}
    (∀ k, 0 ≤ x.depart k ∧ 0 ≤ x.station k ∧ ∀ i, 0 ≤ x.pickup k i) ∧
    (∀ i, 0 ≤ x.rideTime i ∧ 0 ≤ x.excessTime i) ∧
    (∀ i, (∑ k, if z k i then (1:Nat) else 0) = 1) ∧
    (∀ i k, (if z k i then (1:Nat) else 0) =
      (∑ a : Pair p, if a.val.1 = i ∧ x.between k a then 1 else 0) +
        (if x.last k i then 1 else 0)) ∧
    (∀ i k, (if z k i then (1:Nat) else 0) =
      (if x.first k i then 1 else 0) +
        (∑ a : Pair p, if a.val.2 = i ∧ x.between k a then 1 else 0)) ∧
    (∀ k, (if x.active k then (1:Nat) else 0) = (∑ i, if x.first k i then 1 else 0) ∧
      (if x.active k then (1:Nat) else 0) = (∑ i, if x.last k i then 1 else 0)) ∧
    (∀ k, x.carried k = (∑ i, d.party i * (if z k i then 1 else 0)) ∧ x.carried k ≤ d.seats k) ∧
    (∀ i k, (x.excessRiders i:Int) ≥ (x.carried k:Int) - d.party i - d.allowedRiders i -
      ((∑ j, d.party j):Int) * (1 - if z k i then 1 else 0)) ∧
    (∀ k, d.ready k ≤ x.depart k ∧ ∀ i, d.earliest i ≤ x.pickup k i ∧
      x.pickup k i ≤ d.deadline i - d.toStation i/d.speed - d.service i) ∧
    (∀ i k, x.pickup k i ≥ x.depart k + d.fromReady k i/d.speed - m*(1-if x.first k i then 1 else 0)) ∧
    (∀ (a : Pair p) k, x.pickup k a.val.2 ≥ x.pickup k a.val.1 + d.interDistance a/d.speed +
      d.service a.val.1 - m*(1-if x.between k a then 1 else 0)) ∧
    (∀ i k, x.station k ≥ x.pickup k i + d.toStation i/d.speed + d.service i -
      m*(1-if x.last k i then 1 else 0)) ∧
    (∀ k, (∀ i, x.station k ≤ d.deadline i + m*(1-if z k i then 1 else 0)) ∧ x.station k ≤ d.latest k) ∧
    (∀ i k, x.rideTime i ≥ x.station k - x.pickup k i - m*(1-if z k i then 1 else 0)) ∧
    (∀ i, x.excessTime i ≥ x.rideTime i - d.allowedTime i)
  observe := fun _ t => t.1
  value := fun d t =>
    let x := t.1
    d.distanceCost * (∑ k, ((∑ i, d.fromReady k i * (if x.first k i then 1 else 0)) +
      (∑ a, d.interDistance a * (if x.between k a then 1 else 0)) +
      (∑ i, d.toStation i * (if x.last k i then 1 else 0)))) +
    d.fixedCost * (∑ k, if x.active k then 1 else 0) +
    (∑ i, if d.priority i = false then (d.party i : ℝ) *
      (d.timePenalty false * x.excessTime i + d.riderPenalty false * x.excessRiders i) else 0) +
    (∑ i, if d.priority i = true then (d.party i : ℝ) *
      (d.timePenalty true * x.excessTime i + d.riderPenalty true * x.excessRiders i) else 0)
  sense := .min
"""


class AccessTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/03a_public_transit_shared_mobility"
                  / "Station-Feeder-Ridesharing-With-Service-Preferences_TRE_2024")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0081", LEAN, folder, core)
            for label, sub, expected in (
                    ("reconstruct service", _SUB, "equivalent"),
                    ("wrong deadline", _SUB.replace("v = d.deadline i", "v = d.earliest i"), "unknown"),
                    ("drop distance", _SUB.replace("d.distanceCost *", "0 *"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
