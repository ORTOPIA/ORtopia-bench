"""Only an actual lift that survives the input switch proves separation."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_eligibility as strategy


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "True"}
_REF = """
namespace WholeReference
structure Parameter where
  size : Nat
structure Input (p : Parameter) where
  enabled : Fin p.size → Bool
  rate : Fin p.size → ℝ
structure Plan (p : Parameter) where
  useSite : Fin p.size → Bool
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ i, 0 < d.rate i
  feasible := fun d x => ∀ i, x.useSite i = true → d.enabled i = true
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
def gold := WholeReference.model
"""
_SUB = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun _ _ => True
  observe := fun _ x => x
  value := fun d _ => if ∀ i, d.enabled i = true then 0 else 1
  sense := .min
"""


class EligibilityTests(unittest.TestCase):
    def test_filter(self):
        self.assertTrue(strategy.applicable(_REF, _HINT))
        self.assertFalse(strategy.applicable(_REF, dict(_HINT, feasible="WholeReference.Input.enabled d")))
        self.assertFalse(strategy.applicable(_REF, dict(_HINT, observe="other")))
        with self.assertRaises(ValueError):
            strategy.trial(_REF, _HINT, -1)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_change_one_input(self):
        modules = (*strategy.IMPORTS, "Mathlib.Data.Real.Basic", "GraphTransfer", "PlanGraph", "Pilot")
        prefix = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        prefix += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            guarded = _SUB.replace("fun _ _ => True", "fun d x => ∀ i, x.useSite i = true → d.enabled i = true")
            restricted = _REF.replace("0 < d.rate i", "0 < d.rate i ∧ d.enabled i = true")
            for label, ref, sub, result in (
                    ("price may change", _REF, _SUB, "different"),
                    ("guarded", _REF, guarded, "unknown"),
                    ("switch excluded", restricted, _SUB, "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = prefix + ref + sub + strategy.trial(ref, _HINT) + "end\n"
                    witness = 0 if result == "different" else None
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), (result, (1, 1, witness), None))


if __name__ == "__main__":
    unittest.main()
