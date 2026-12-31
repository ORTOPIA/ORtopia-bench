"""Check Parcel graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_parcel as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".units .position .board .alight .origin .destination"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) Nat where
  Raw := fun _ => Plan p
  accepts := legal
  sense := .max
  observe := fun _ x => x
  feasible := fun d x =>
    let ok := fun k l s t => d.board l s = true ∧ d.origin k s = true ∧
        d.alight l t = true ∧ d.destination k t = true ∧ d.position l s < d.position l t
    let q := fun k l s t => if ok k l s t then x.units k l s t else 0
    (∀ k l s t, x.units k l s t > 0 → ok k l s t) ∧
    (∑ s, d.stationFee s * (if x.stopOn s then 1 else 0)) +
    ((∑ l, d.lineFee l * (if x.lineOn l then 1 else 0)) +
      (∑ f, d.fleetFee f * (if x.fleetOn f then 1 else 0))) ≤ d.budget ∧
    (∑ s, if x.stopOn s then 1 else 0) ≤ d.maxStops ∧
    (∑ l, if x.lineOn l then 1 else 0) ≤ d.maxLines ∧
    (∑ f, if x.fleetOn f then 1 else 0) ≤ d.maxFleets ∧
    (∀ l, x.lineOn l = true → x.fleetOn (d.fleetOf l) = true) ∧
    (∀ s, x.stopOn s = true → ∃ l, d.visits l s = true ∧ x.lineOn l = true) ∧
    (∀ l, x.lineOn l = true → (∃ s, d.board l s = true ∧ x.stopOn s = true) ∧
        (∃ t, d.alight l t = true ∧ x.stopOn t = true)) ∧
    (∀ f, x.fleetOn f = true → ∃ l, d.fleetOf l = f ∧ x.lineOn l = true) ∧
    (∀ k, ((∑ l, ∑ s, ∑ t, q k l s t : Nat) : ℝ) ≤ d.demand k) ∧
    (∀ l, ((∑ k, ∑ s, ∑ t, q k l s t : Nat) : ℝ) ≤ d.lineCapacity l * (if x.lineOn l then 1 else 0)) ∧
    (∀ s, (((∑ k, ∑ l, ∑ t, q k l s t) + (∑ k, ∑ l, ∑ t, q k l t s) : Nat) : ℝ)
        ≤ d.stationCapacity s * (if x.stopOn s then 1 else 0))
  value := fun d x => ∑ k, ∑ l, ∑ s, ∑ t,
    if d.board l s = true ∧ d.origin k s = true ∧ d.alight l t = true ∧
        d.destination k t = true ∧ d.position l s < d.position l t then x.units k l s t else 0
"""


class ParcelTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery"
                  / "Public-Transit-Parcel-Delivery_TRB_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0279", LEAN, folder, core)
            for label, sub, expected in (
                    ("correct mask", _SUB, "equivalent"),
                    ("wrong endpoint", _SUB.replace("q k l t s", "q k l s t"), "unknown"),
                    ("doubled total", _SUB.replace("then x.units k l s t else 0",
                                                    "then 2*x.units k l s t else 0"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
