"""Proof-kernel regressions for two costs attached to one public plan."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_projection_edge as strategy


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {
    "raw_type": "((GPlan p) × (((ℝ) × (Nat)) × (ℝ)))",
    "observe": "(Prod.fst x)",
    "feasible": "(Prod.snd (Prod.snd x)) = (Prod.fst (Prod.fst (Prod.snd x)))",
    "value": "((WholeReference.Input.price d) * (Prod.snd (Prod.snd x)))",
}

_REFERENCE = """
namespace WholeReference
structure Parameter where
  size : Nat
structure Input (_ : Parameter) where
  price : ℝ
structure Plan (_ : Parameter) where
  action : ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.size ∧ 0 ≤ d.price
  feasible := fun _ x => x.action = 0
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
def gold := WholeReference.model
"""

_CANDIDATE = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p × ((ℝ × Nat) × ℝ)
  accepts := fun _ => True
  feasible := fun _ x => x.1.action = 0 ∧ 0 ≤ x.2.1.1 ∧ x.2.2 = x.2.1.1
  observe := fun _ x => x.1
  value := fun d x => d.price * x.2.2
  sense := .min
"""


class ProjectionEdgeTest(unittest.TestCase):
    def test_applicability_and_isolation(self):
        self.assertTrue(strategy.applicable(_REFERENCE, _HINT))
        self.assertFalse(strategy.applicable(_REFERENCE, dict(_HINT, value="(0)")))
        self.assertFalse(strategy.applicable(_REFERENCE, dict(_HINT, observe="x")))
        self.assertFalse(strategy.applicable(_REFERENCE.replace("=> x\n", "=> x.1\n"), _HINT))
        code = strategy.trial(_REFERENCE, dict(_HINT, value=_HINT["value"] + "\n#exit"), 2)
        self.assertIn("namespace Trial2", code)
        self.assertIn("(⟨0⟩, ((t, 0), t))", code)
        self.assertNotIn("#exit", code)
        with self.assertRaises(ValueError):
            strategy.trial(_REFERENCE, _HINT, index="1\n#exit")

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_two_lifts_and_controls(self):
        modules = (*strategy.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        prefix = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        prefix += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, expected in (
                ("two costs", _REFERENCE, _CANDIDATE, ("different", (1, 1, 0), None)),
                ("fixed slack", _REFERENCE, _CANDIDATE.replace("0 ≤ x.2.1.1", "0 = x.2.1.1"),
                 ("unknown", (1, 1, None), None)),
                ("same costs", _REFERENCE, _CANDIDATE.replace("d.price * x.2.2", "(0:ℝ)"),
                 ("unknown", (1, 1, None), None)),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    # Reuse the hint. The actual definitions must independently justify the proof.
                    source = prefix + ref + sub + strategy.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, source, 1), expected)


if __name__ == "__main__":
    unittest.main()
