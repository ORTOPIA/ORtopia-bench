"""Boundary tests for the public waiting time of a paired route."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_return_wait as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_ALIASES = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
"""
_SUB = """
abbrev RouteLift (p : GParam) : Type :=
  let payload := Pair p → Node p → ℝ
  let clocks := Scenario p → Pair p → Node p → ℝ
  let times := Scenario p → Node p → ℝ
  let flags := Scenario p → Node p → Bool
  Plan p × (Pair p → Node p → Nat) × payload × payload × clocks × clocks ×
    times × clocks × times × times × flags × flags ×
    (Scenario p → Pair p → Node p → Bool) × (Scenario p → Pair p → ℝ)

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => RouteLift p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ s k (i : Node p), i.val ≤ p.customers → 0 ≤ (Prod.fst x).waiting s k i) ∧
    (∀ k i j, (Prod.fst x).together k i j = true → i ≠ j) ∧
    (∀ k i, (Prod.fst x).servedByDrone k i = true → i ∈ d.eligible) ∧
    (∀ k i j, (Prod.fst x).truck k i j = true → (Prod.fst x).drone k i j = false)
  observe := fun _ x => x.1
  value := fun _ _ => 0
  sense := .min
"""
_HINT = {"observe": "(Prod.fst x)", "feasible": _SUB}
_ALL = _SUB.replace("i.val ≤ p.customers", "i.val ≤ p.customers + 1")
_ZERO = _SUB.replace("i.val ≤ p.customers → 0 ≤", "i.val = p.customers + 1 → 0 =")


class ReturnWaitTests(unittest.TestCase):
    def test_scope(self):
        ref = ("structure Decision def serviceTime def endDay def timing "
               "def terminal def fliesIn def routing 0 ≤ x.waiting s k i")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="x")))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, feasible="")))
        self.assertFalse(strategy.applicable(ref.replace("0 ≤", "0 <"), _HINT))
        self.assertNotIn("#exit", strategy.source(ref, dict(_HINT, feasible=_SUB + "#exit")))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_terminal(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/06_unmanned_aerial_vehicles"
                  / "Multi-Visit-Truck-Drone-Routing-With-Soft-Time-Windows_TRB_2024")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        prefix = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        prefix += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        proof = strategy.source(ref, _HINT)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0470", LEAN, folder, core)
            for label, sub, expected in (
                    ("origin and customer", _SUB, "different"),
                    ("all stops", _ALL, "unknown"),
                    ("fixed return time", _ZERO, "unknown")):
                with self.subTest(label=label), proof_limits.proof_window(), proof_limits.attempt_window(45):
                    src = solver_search._header(prefix + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
