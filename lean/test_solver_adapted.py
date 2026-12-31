"""Policies that differ off the realized trajectory remain public plans."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_adapted as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"raw_type": "(GPlan p)", "observe": "x", "feasible": "(x epoch state) = (x (0) state)"}
_ALIASES = """
open WaitAndRouting
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue := WholeReference.Value
"""
_RULE = """
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (model p).accepts
  feasible := fun d x => (∀ k s, x k s = x 0 s) ∧ (model p).feasible d x
  observe := fun _ x => x
  value := (model p).value
  sense := .max
"""


class AdaptedTests(unittest.TestCase):
    def test_scope_and_isolation(self):
        wrapper = "abbrev Plan (p : Parameter) := Routing.Plan p\ndef model p := Routing.model p"
        self.assertTrue(strategy.applicable(wrapper, _HINT))
        self.assertFalse(strategy.applicable(wrapper, dict(_HINT, observe="x.1")))
        self.assertFalse(strategy.applicable(wrapper, dict(_HINT, feasible="(x epoch s) = (x 0 t)")))
        self.assertFalse(strategy.applicable(wrapper, dict(_HINT, feasible="(x 0 s) = (x 0 s)")))
        text = strategy.source(wrapper, dict(_HINT, feasible=_HINT["feasible"] + "\n#exit"))
        self.assertIn("open Routing", text)
        self.assertNotIn("#exit", text)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_stopping_time(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery"
                  / "Stochastic-Request-Acceptance-And-Vehicle-Routing_TS_2019")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        proof = strategy.source(ref, _HINT)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0459", LEAN, folder, core)
            for name, sub, expected in (
                ("unrestricted", _RULE, "different"),
                ("swapped rows", _RULE.replace("(∀ k s, x k s = x 0 s) ∧ (model p).feasible d x",
                                               "(model p).feasible d x ∧ (∀ k s, x k s = x 0 s)"), "different"),
                ("during horizon", _RULE.replace("∀ k s, ", "∀ k s, k < p.epochBound → "), "unknown"),
                ("original rule", "def submitted := WholeReference.model\n", "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    # The unchanged proposal must fail if the actual restriction disappears.
                    src = solver_search._header(header + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
