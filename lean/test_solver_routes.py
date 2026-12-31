"""Equivalent operation lists, with independent cost and connectivity controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_routes as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "List.Nodup List.toFinset", "value": "List.foldl"}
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
    (∀ o ∈ x.selected, o.truck.Nodup ∧ o.robot.Nodup ∧
      (∀ i ∈ o.truck.toFinset, i ∉ o.robot.toFinset) ∧ o.robot.length ≤ d.robotCapacity) ∧
    (∀ v : Node p, (∑ o ∈ x.selected, if o.departure = v ∨ o.reunion = v ∨
      (∃ i, v = some i ∧ (i ∈ o.truck.toFinset ∨ i ∈ o.robot.toFinset)) then (1:Nat) else 0) ≥ 1) ∧
    (∀ v : Node p, (∑ o ∈ x.selected, if o.departure = v then (1:Nat) else 0) ≤
      if x.boundary v then 1 else 0) ∧
    (∀ v : Node p, (∑ o ∈ x.selected, if o.departure = v then (1:Nat) else 0) =
      ∑ o ∈ x.selected, if o.reunion = v then 1 else 0) ∧
    x.boundary none = true ∧ (∑ o ∈ x.selected, if o.reunion = none then (1:Nat) else 0) ≥ 1 ∧
    (∀ s : Finset (Node p), s.card ≠ 0 ∧ none ∉ s → ∀ v ∈ s,
      (∑ o ∈ x.selected, if o.departure ∉ s ∧ o.reunion ∈ s then (1:Nat) else 0) ≥
        if x.boundary v then 1 else 0)
  observe := fun _ x => x
  value := fun d x => ∑ o ∈ x.selected,
    let duration := fun (l : List (Fin p)) (v : ℝ) =>
      let t := l.foldl (fun (t : Node p × ℝ) j =>
        (some j,t.2 + 3600 * d.distance t.1 (some j) / v)) (o.departure,0)
      t.2 + 3600 * d.distance t.1 o.reunion / v
    max (duration o.truck d.truckSpeed + d.service * (o.truck.length:ℝ) +
         if o.reunion = none then 0 else d.service)
        (if o.robot.length = 0 then 0 else duration o.robot d.robotSpeed +
          d.service * (o.robot.length:ℝ) + d.loadTime + d.unloadTime)
  sense := .min
"""


class RouteTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_fold_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery"
                  / "Truck-And-Robot-Delivery-Coordination_TRE_2020")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0177", LEAN, folder, core)
            for label, sub, expected in (
                    ("fold transfer", _SUB, "equivalent"),
                    ("reversed cut", _SUB.replace("o.departure ∉ s", "o.departure ∈ s"), "unknown"),
                    ("missing terminal visit", _SUB.replace("else d.service)", "else 0)"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
