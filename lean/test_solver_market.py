"""Compare a free parent bit with a forced inactive choice."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_market, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".parent .slow .offered .reserveOffer ∃"}
_SUB = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  feasible := fun d x =>
    (∀ g, if d.slow g then x.offered g ≤ 1 else True) ∧
    (∀ g, d.reserveOffer g * x.offered g ≤ d.totalPower g) ∧
    (∃ a b c e f g h i : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧
      0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h ∧ 0 ≤ i ∧ a+b+c+e+f+g+h+i ≤ 0)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class MarketTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_fast_parent(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/07_energy_infrastructure"
                  / "Zonal-Power-Market-Clearing_OR(UTD-24)_2021")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_market.applicable(ref, _HINT))
        self.assertFalse(solver_market.applicable(ref, dict(_HINT, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0209", LEAN, folder, core)
            for fallback, status, index in (("True", "different", 0), ("x.parent g = false", "unknown", None)):
                with self.subTest(fallback=fallback), proof_limits.proof_window():
                    sub = _SUB.replace("else True", f"else {fallback}")
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_market.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
