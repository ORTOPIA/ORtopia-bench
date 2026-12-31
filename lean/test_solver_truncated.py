"""Kernel regressions for a counting cut at zero cardinality."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_truncated as strategy


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"feasible": "(((∑ i, f i) : (Nat)) ≤ ((WholeReference.Parameter.rows p) - (1)))"}

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  modes : Nat
  rows : Nat
abbrev Tag (p : Parameter) := Fin p.rows → Bool
structure Input (p : Parameter) where
  weight : Fin p.modes → ℝ
  forbidden : Finset (Tag p)
structure Plan (p : Parameter) where
  tag : Tag p
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => (∑ k, d.weight k) = 1 ∧ (∀ s, s ∈ d.forbidden)
  feasible := fun d x => x.tag ∉ d.forbidden
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold := WholeReference.model
"""

_CANDIDATE = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun d x => ∀ s ∈ d.forbidden,
    (∑ i, if x.tag i = s i then 1 else 0 : Nat) ≤ p.rows - 1
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class TruncatedTest(unittest.TestCase):
    def test_scope_and_safe_generation(self):
        self.assertTrue(strategy.applicable(_REFERENCE, _HINT))
        self.assertFalse(strategy.applicable(_REFERENCE, {"feasible": _HINT["feasible"].replace("Nat", "Int")}))
        self.assertFalse(strategy.applicable(_REFERENCE.replace("∉", "∈"), _HINT))
        text = strategy.trial(_REFERENCE, {"feasible": _HINT["feasible"] + "\n#exit"}, index=2)
        self.assertIn("namespace Trial2", text)
        self.assertIn("⟨1, 0⟩", text)
        self.assertNotIn("#exit", text)
        with self.assertRaises(ValueError):
            strategy.trial(_REFERENCE, _HINT, index="1\n#exit")

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_truncated_and_strict_counts(self):
        modules = (*strategy.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        prefix = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        prefix += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, expected in (
                ("truncated bound", _REFERENCE, _CANDIDATE, ("different", (1, 1, 0), None)),
                ("exact exclusion", _REFERENCE, _CANDIDATE.replace("≤ p.rows - 1", "< p.rows"),
                 ("unknown", (1, 1, None), None)),
                ("positive size required", _REFERENCE.replace("=> (∑ k", "=> 0 < p.rows ∧ (∑ k"),
                 _CANDIDATE, ("unknown", (1, 0, None), None)),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    # Keep the same candidate hint to ensure the kernel checks the actual formulas.
                    source = prefix + ref + sub + strategy.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, source, 1), expected)


if __name__ == "__main__":
    unittest.main()
