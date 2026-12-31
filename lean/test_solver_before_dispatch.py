"""Testing whether a dispatch is mandatory before the root period."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_before_dispatch as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_ALIASES = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
"""
_INVEST = "(∀ b, 0 ≤ x.installed b ∧ x.installed b ≤ d.powerCapacity b)"
_ROW = """(∀ h : History p, (∀ e ∈ h.toFinset, e.1 ≤ p.periods) →
    ∀ k : Fin p.periods, 0 ≤ k.val →
      ∃ v, x.dispatch h (Fin.val k) = Option.some v ∧ ∀ g, 0 ≤ v.active g)"""
_RULE = """
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => @rows@
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""
_HINT = {"raw_type": "(GPlan p)", "observe": "x", "feasible": _ROW}


class BeforeDispatchTests(unittest.TestCase):
    def test_scope_and_isolation(self):
        ref = ("structure Dispatch structure Policy def eligible def observation def operating "
               "Option (Dispatch p) History p start h ≤ t def radial")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="x.1")))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, feasible=_INVEST)))
        self.assertFalse(strategy.applicable(ref.replace("Option (Dispatch p)", "Dispatch p"), _HINT))
        proof = strategy.source(ref, dict(_HINT, feasible=_ROW + "\n#exit"))
        self.assertNotIn("#exit", proof)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_root_date(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/07_energy_infrastructure"
                  / "Distribution-Grid-Storage-And-Recovery_IJOC(UTD-24)_2022")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        proof = strategy.source(ref, _HINT)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0436", LEAN, folder, core)
            for name, row, expected in (
                ("zero-based", _INVEST + " ∧ " + _ROW, "different"),
                ("swapped", _ROW + " ∧ " + _INVEST, "different"),
                ("standalone", _ROW, "different"),
                ("one-based", _ROW.replace("(Fin.val k)", "(Fin.val k + 1)"), "unknown"),
                ("skip zero", _ROW.replace("0 ≤ k.val", "1 ≤ k.val"), "unknown"),
                ("identity", None, "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window(), proof_limits.attempt_window(45):
                    sub = _RULE.replace("@rows@", row) if row else "def submitted := WholeReference.model\n"
                    src = solver_search._header(header + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
