"""Counterexamples to observation maps that reveal masked coordinates."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_projection, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_COMPILED = {"observe": "(Prod.fst x)"}

_REFERENCE = """
namespace WholeReference
structure Parameter where
  n : Nat
structure Input (p : Parameter) where
  active : Finset Nat
structure Plan (p : Parameter) where
  enabled : Fin p.n → Nat → Bool

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun _ _ => True
  observe := fun d x => ⟨fun i t => decide (t ∈ d.active) && x.enabled i t⟩
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
def gold := WholeReference.model
"""

_SUBMISSION = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p × ℝ
  accepts := fun _ => True
  feasible := fun _ x => x.2 = 1
  observe := fun d x => x.1
  value := fun _ _ => 0
  sense := .min
"""


class ProjectionTest(unittest.TestCase):
    def test_respects_feedback_slots(self):
        def check(_, work, source, samples):
            self.assertEqual(samples, 1)
            self.assertIn("have away := congrArg", source)
            self.assertNotIn("namespace Trial1", source)
            return "unknown", (1, 1, None), None

        prior = {"separation": {"completed": 1, "admitted_indices": [0]}}
        with proof_limits.proof_window():
            verdict, trace = solver_search.separate(check, None, None, "", _REFERENCE,
                                                    _COMPILED, 1, previous=prior)
        self.assertEqual(verdict, "unknown")
        self.assertEqual(trace["attempted"], 1)
        self.assertEqual(trace["profiles"], ["masked-coordinate"])

    def test_selection(self):
        self.assertTrue(solver_projection.applicable(_REFERENCE, _COMPILED))
        self.assertFalse(solver_projection.applicable(_REFERENCE, {"observe": "x"}))
        self.assertFalse(solver_projection.applicable(_REFERENCE.replace("&&", "||"), _COMPILED))
        self.assertNotIn("#exit", solver_projection.trial(_REFERENCE, dict(_COMPILED, feasible="#exit")))
        with self.assertRaises(ValueError):
            solver_projection.trial(_REFERENCE, _COMPILED, "0\n#exit")

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_observations(self):
        header = "".join(f"import {m}\n" for m in (*solver_projection.IMPORTS,
                          "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot"))
        header += kernel.OPTIONS + "set_option linter.unreachableTactic false\n"
        header += "set_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        masked = _SUBMISSION.replace("=> x.1\n",
                                     "=> ⟨fun i t => decide (t ∈ d.active) && x.1.enabled i t⟩\n")
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, expected in (
                ("visible outside", _REFERENCE, _SUBMISSION, ("different", (1, 1, 0), None)),
                ("both masked", _REFERENCE, masked, ("unknown", (1, 1, None), None)),
                ("infeasible", _REFERENCE, _SUBMISSION.replace("x.2 = 1", "False"),
                 ("unknown", (1, 1, None), None)),
                ("inadmissible", _REFERENCE.replace("fun _ => True", "fun _ => False"), _SUBMISSION,
                 ("unknown", (1, 0, None), None)),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    trial = solver_projection.trial(ref, _COMPILED)
                    result = kernel._proof_result(compiler, core, header + ref + sub + trial + "end\n", 1)
                    self.assertEqual(result, expected)


if __name__ == "__main__":
    unittest.main()
