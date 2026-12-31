"""Check BinaryProduct graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_binary_product as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": "Prod.snd Int .attached .used"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
abbrev Z (p : GParam) := Fin p.hubs → Fin p.stations → Fin p.arcs → Bool
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × Z p
  accepts := legal
  sense := .min
  observe := fun _ x => x.1
  feasible := fun d x =>
    (∀ s i (k : Node p), (∑ e, if d.origin e = k then (if x.1.used s i e = true then (1 : Int) else 0) else 0) -
       (∑ e, if Sum.inr (d.destination e) = k then (if x.1.used s i e = true then (1 : Int) else 0) else 0) =
        if k = .inl s then (if x.1.attached s i = true then (1 : Int) else 0) else if k = .inr i then -(if x.1.attached s i = true then (1 : Int) else 0) else 0) ∧
    (∀ s i, (∑ e, if d.origin e = .inl s then (if x.1.used s i e = true then (1 : Int) else 0) else 0) ≤ 1) ∧
    (∀ s i e, (if x.1.used s i e = true then (1 : Int) else 0) ≤ (if x.1.attached s i = true then (1 : Int) else 0)) ∧
    (∀ i, (∑ s, (if x.1.attached s i = true then (1 : Int) else 0)) ≤ 1) ∧
    (∀ n, (∑ s, ∑ i, (if d.demandDistance i n ≤ d.radius then (1:Int) else 0) *
      (if x.1.attached s i = true then (1 : Int) else 0)) ≥ 1) ∧
    (∀ s i e, (if x.1.used s i e = true then (1 : Int) else 0) ≤ (if x.1.active (d.destination e) = true then (1 : Int) else 0)) ∧
    (∀ s i e, (if x.2 s i e = true then (1 : Int) else 0) ≤ (if x.1.used s i e = true then (1 : Int) else 0) ∧
      (if x.2 s i e = true then (1 : Int) else 0) ≤ (if x.1.attached s i = true then (1 : Int) else 0) ∧
      (if x.2 s i e = true then (1 : Int) else 0) ≥ (if x.1.used s i e = true then (1 : Int) else 0) + (if x.1.attached s i = true then (1 : Int) else 0) - 1)
  value := fun d x => d.theta / d.travelScale *
    (∑ s, ∑ i, ∑ e, d.length e * bit (x.2 s i e)) +
    (1 - d.theta) / d.facilityScale * (∑ i, bit (x.1.active i))
"""


class BinaryProductTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/06_unmanned_aerial_vehicles"
                  / "Drone-Relay-Charging-Network-Design_TRC_2022")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0164", LEAN, folder, core)
            for label, sub, expected in (
                    ("and", _SUB, "equivalent"),
                    ("relaxed lower bound", _SUB.replace("- 1)", "- 2)"), "unknown"),
                    ("changed cost", _SUB.replace("d.length e *", "2 * d.length e *"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
