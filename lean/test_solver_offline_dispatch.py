"""Check the public dispatch link for online and offline generators."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_offline_dispatch as strategy, solver_search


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
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × ((g : G p) → Fin (p.samples g) → ℝ) ×
    (C p → (I p → ℝ × ℝ) × (G p → ℝ × ℝ) × (E p → Bool → ℝ × ℝ) ×
      ℝ × ((E p ⊕ (I p × Bool × Bool)) → Option (Option Bool) → ℝ))
  accepts := fun _ => True
  feasible := fun d x =>
    let internal := fun k => (x.2.2 k).2.1
    (∀ g, (d.gen g).online = true →
      x.1.active g = (∑ j, d.sampleMW g j * x.2.1 g j) ∧
      x.1.active g = (internal none g).1 ∧ x.1.reactive g = (internal none g).2) ∧
    (∀ k g, d.outage k = .inr g → internal (some k) g = (0,0)) ∧
    (∀ g, (d.gen g).online = false → internal none g = (0,0))
  observe := fun _ x => x.1
  value := fun _ _ => 0
  sense := .min
"""
_HINT = {"observe": "(Prod.fst x)", "feasible": _SUB}
_LINK = _SUB.replace("→ internal none g = (0,0)",
                     "→ internal none g = (0,0) ∧ x.1.active g = (internal none g).1")
_ZERO = _SUB.replace("→ internal none g = (0,0)", "→ x.1.active g = 0 ∧ x.1.reactive g = 0")


class OfflineDispatchTests(unittest.TestCase):
    def test_scope(self):
        ref = ("structure Generator structure State structure Run structure Plan private def genOn "
               "private def bounds private def response private def interpolation private def valid "
               "x.active g = 0")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="x")))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, feasible="")))
        self.assertFalse(strategy.applicable(ref.replace("genOn", "enabled"), _HINT))
        self.assertNotIn("#exit", strategy.source(ref, dict(_HINT, feasible=_SUB + "#exit")))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_dispatch(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/07_energy_infrastructure"
                  / "AC-Grid-Regional-Contingency-Response_OR(UTD-24)_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        prefix = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        prefix += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        proof = strategy.source(ref, _HINT)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0439", LEAN, folder, core)
            for label, sub, expected in (
                    ("online link", _SUB, "different"),
                    ("full link", _LINK, "unknown"),
                    ("zero when offline", _ZERO, "unknown")):
                with self.subTest(label=label), proof_limits.proof_window(), proof_limits.attempt_window(45):
                    src = solver_search._header(prefix + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
