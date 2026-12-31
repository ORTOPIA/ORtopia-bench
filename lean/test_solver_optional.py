"""A masked edge can still be publicly observable at the depot."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import proof_limits
from whole import general_kernel as kernel, solver_optional, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_REF = """
namespace WholeReference
structure Parameter where
  stops : Nat
abbrev Node (p : Parameter) := Option (Fin p.stops)
structure Input (p : Parameter) where
  cost : Node p → Node p → ℝ
structure Route (p : Parameter) where
  picked : Node p → Node p → Bool
structure Plan (p : Parameter) where
  route : Route p
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ i j, i ≠ j → 0 ≤ d.cost i j
  feasible := fun _ x => ∀ i, x.route.picked i i = false
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold := WholeReference.model
"""
_SUB = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p × (Fin p.stops → ℝ)
  accepts := fun _ => True
  feasible := fun _ x =>
    ∀ i j : Option (Fin p.stops), i ≠ j → x.1.route.picked i j = false
  observe := fun _ x => x.1
  value := fun _ _ => 0
  sense := .min
"""
_HINT = {"observe": "(Prod.fst x)", "feasible": _SUB + "#exit"}


class OptionalTests(unittest.TestCase):
    def test_fallback_only(self):
        self.assertTrue(solver_optional.applicable(_REF, _HINT))
        self.assertFalse(solver_optional.applicable(_REF, dict(_HINT, observe="x")))
        self.assertNotIn("#exit", solver_optional.trial(_REF, _HINT))
        with patch.object(solver_search.solver_inputs, "candidates", return_value=[]):
            def check(_, __, src, samples=0):
                self.assertEqual(samples, 1)
                self.assertIn("theorem depot", src)
                return "unknown", (1, 1, None), None
            with proof_limits.proof_window():
                status, info = solver_search.separate(check, None, None, "", _REF, _HINT, 1)
                self.assertEqual(status, "unknown")
                self.assertEqual(info["profiles"], ["optional-diagonal"])

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_depot(self):
        imports = (*solver_optional.IMPORTS, "Mathlib.Data.Real.Basic", "GraphTransfer", "PlanGraph", "Pilot")
        header = "".join(f"import {m}\n" for m in imports) + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for ref, sub, verdict in (
                (_REF, _SUB, ("different", (1, 1, 0), None)),
                (_REF, _SUB.replace("i ≠ j →", "i = j →"), ("unknown", (1, 1, None), None)),
                (_REF.replace("fun d => ∀", "fun d => 0 < p.stops ∧ ∀"),
                 _SUB, ("unknown", (1, 0, None), None)),
            ):
                with self.subTest(verdict=verdict), proof_limits.proof_window():
                    src = header + ref + sub + solver_optional.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), verdict)


if __name__ == "__main__":
    unittest.main()
