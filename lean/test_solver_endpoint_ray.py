"""Exercise a lifted cost curve at zero output."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_endpoint_ray, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": ".breakMW"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × ((t : T p) → (Fin (p.pieces t) → Bool) × (Fin (p.pieces t) → ℝ) × ℝ)
  accepts := (WholeReference.model p).accepts
  feasible := fun d x =>
    (∀ t, 0 ≤ x.1.output t) ∧ (∀ t k, 0 ≤ (x.2 t).2.1 k) ∧
    (∀ t, x.1.output t ≤ d.high) ∧ (∀ t, x.1.output t ≤ d.normalRamp) ∧
    (∀ t, x.1.output t ≤ d.switchRamp) ∧ (∀ t, 0 ≤ (x.2 t).2.2) ∧
    (∀ t, x.1.output t ≤ d.fuelLimit) ∧ ((∑ t, x.1.output t) ≤ d.fuelLimit) ∧
    (∀ t, (∑ k, if (x.2 t).1 k then (1:ℝ) else 0) = 1) ∧
    (∀ t k, let a : ℝ := if (x.2 t).1 k then 1 else 0
            d.breakMW t k.castSucc * a ≤ (x.2 t).2.1 k ∧
              (x.2 t).2.1 k ≤ d.breakMW t k.succ * a) ∧
    (∀ t, x.1.output t = ∑ k, (x.2 t).2.1 k) ∧
    (∀ t, (x.2 t).2.2 = 0)
  observe := fun _ x => x.1
  value := fun _ _ => 0
  sense := .min
"""


class EndpointTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_offline_unit(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/07_energy_infrastructure"
                  / "Fuel-Constrained-Generator-Commitment_IJOC(UTD-24)_2022")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_endpoint_ray.applicable(ref, _HINT))
        self.assertFalse(solver_endpoint_ray.applicable(ref, dict(_HINT, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0057", LEAN, folder, core)
            for lower, status, index in (("d.breakMW t k.castSucc", "different", 0), ("0", "unknown", None)):
                with self.subTest(lower=lower), proof_limits.proof_window():
                    sub = _SUB.replace("d.breakMW t k.castSucc", lower)
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_endpoint_ray.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
