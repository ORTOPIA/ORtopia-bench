"""Check Journey graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_journey as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "List.foldl .predictedBusy .reserved .routes", "value": "List.foldl"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  sense := .min
  observe := fun _ x => x
  feasible := fun d x =>
    (∀ r ∈ x.routes, r.length > 0 ∧ r.Nodup) ∧
    (∀ r ∈ x.routes, ((r.map d.demand).sum : ℝ) ≤ d.capacity) ∧
    (∀ r ∈ x.routes,
      let s := r.foldl (fun (s : N p × ℝ × ℝ × ℝ) i =>
        let b := s.2.1 + d.transit s.1 (some i)
        (some i,b + d.service,s.2.2.1 + b,max s.2.2.2 b)) (none,0,0,0)
      s.2.2.2 ≤ d.deadline) ∧
    x.routes.card ≤ p.drivers - d.busyNow.val ∧
    (∀ i : I p, (∑ r ∈ x.routes, if i ∈ r then 1 else 0 : Nat) = 1) ∧
    (∀ t, (∑ i, if x.dispatch t = i then 1 else 0 : Nat) = 1) ∧
    (∀ t i, d.predictedCost t i = none → x.dispatch t ≠ i) ∧
    (∀ t, (∑ i, if x.reserved t = i then 1 else 0 : Nat) = 1) ∧
    (∀ t, (x.reserved t).val ≥ ∑ r ∈ x.routes,
      let s := r.foldl (fun (s : N p × ℝ) i =>
        (some i,s.2 + d.transit s.1 (some i) + d.service)) (none,0)
      if s.2 + d.transit s.1 none > d.time t - d.now then 1 else 0) ∧
    (∀ t : T p, (∑ m : T p, if m.val ≤ t.val then
        (∑ i, d.predictedBusy m t i * (if x.dispatch m = i then 1 else 0)) else 0) ≤
       (p.drivers : ℝ) - (d.busyLater t).val - (x.reserved t).val)
  value := fun d x => (∑ r ∈ x.routes,
    let s := r.foldl (fun (s : N p × ℝ × ℝ) i =>
      let b := s.2.1 + d.transit s.1 (some i)
      (some i,b + d.service,s.2.2 + b)) (none,0,0)
    s.2.2) + ∑ t, ∑ i, (d.predictedCost t i).elim 0
      (fun a => a * (if x.dispatch t = i then 1 else 0))
"""


class JourneyTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery"
                  / "Store-Delivery-Dispatch-And-Routing_MSOM(UTD-24)_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0067", LEAN, folder, core)
            for label, sub, expected in (
                    ("delivery times", _SUB, "equivalent"),
                    ("early return", _SUB.replace(" + d.service)) (none,0)", ")) (none,0)"), "unknown"),
                    ("charge service", _SUB.replace("s.2.2 + b))", "s.2.2 + b + d.service))"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
