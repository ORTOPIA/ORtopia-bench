"""Check PartitionCount graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_partition_count as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "((staff) ∧ (∃ w : Fin p.extraPartitions → ℝ, (∑ j, w j) = 1 ∧ True))"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => ((∀ k s, 1 ≤ x.staff k s) ∧
    (∀ r : Risk, ∀ i : Health, ∀ t : Month p, ∃ w : Fin p.extraPartitions → ℝ,
      (∑ j, w j) = 1 ∧ ∀ j, w j = 0 ∨ w j = 1))
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .max
"""


class PartitionCountTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/09_healthcare"
                  / "Veterans-HIV-Screening-And-Care-Planning_OR(UTD-24)_2015")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0172", LEAN, folder, core)
            for label, sub, expected in (
                    ("no buckets", _SUB, "different"),
                    ("include base", _SUB.replace("Fin p.extraPartitions", "Fin (p.extraPartitions+1)"), "unknown"),
                    ("zero mass", _SUB.replace("w j) = 1", "w j) = 0"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
