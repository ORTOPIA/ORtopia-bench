"""Check optimal pricing laws for an observable type with zero prior mass."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_null_type, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "∀ i c, Strategies.first x i c = Measure.dirac d"}
_SUB = """
open WholeReference MeasureTheory
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  feasible := fun d x =>
    probabilityStrategies x ∧ (∀ i c, x.first i c = Measure.dirac d) ∧
    consistent d x ∧ continuationOptimal x ∧ initialOptimal d x
  observe := fun _ x => x
  value := interim
  sense := .max
"""


class NullTypeTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_pinning_of_initial_laws(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/08_finance_business"
                  / "Dynamic-Pricing-With-Uncertain-Capacities_MS(UTD-24)_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_null_type.applicable(ref, _HINT))
        self.assertFalse(solver_null_type.applicable(ref, dict(_HINT, observe="x.1")))
        self.assertFalse(solver_null_type.applicable(ref, dict(_HINT, feasible="Strategies.first")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0496", LEAN, folder, core)
            for price, want in (("d", ("different", (1, 1, 0), None)),
                                ("(if c then 1 else d)", ("unknown", (1, 1, None), None))):
                with self.subTest(price=price), proof_limits.proof_window():
                    sub = _SUB.replace("Measure.dirac d", "Measure.dirac " + price)
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_null_type.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), want)


if __name__ == "__main__":
    unittest.main()
