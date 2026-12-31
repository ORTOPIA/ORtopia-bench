"""An empty inner sum matters only when the outer quantifier has an index."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_boundary, solver_inputs, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  rows : Nat
  width : Fin rows → Nat
structure Input (p : Parameter) where
  unit : ℝ
structure Plan (p : Parameter) where
  mass : (i : Fin p.rows) → Fin (p.width i) → ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.unit
  feasible := fun _ x => ∀ i, (∑ j, x.mass i j) = 1
  observe := fun _ x => x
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
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun _ x => ∀ i, p.width i > 0 → (∑ j, x.mass i j) = 1
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""

_GUARD = ("∀ v4 : (Fin (WholeReference.Parameter.rows p)), "
          "((((WholeReference.Parameter.width p) v4) > (0)) → ((∑ v6, ... ) = 1))")


def _cases(guard):
    return list(solver_boundary.proposals(_REFERENCE, {"feasible": guard}, solver_inputs.candidates(_REFERENCE)))


class EmptySumTest(unittest.TestCase):
    def test_dimension_mask(self):
        cases = _cases(_GUARD)
        self.assertEqual(len(cases), 1)
        self.assertEqual(cases[0][0], ("⟨1, (fun _ => 0)⟩", "⟨0⟩"))
        self.assertEqual(cases[0][2], "boundary")
        self.assertEqual(_cases(_GUARD + " ∧ " + _GUARD), cases)
        self.assertEqual(_cases(_GUARD.replace("width", "unknown")), [])
        self.assertEqual(_cases(_GUARD.replace("> (0)", "≥ (0)")), [])
        self.assertNotIn("#exit", str(_cases(_GUARD + "\n#exit")))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_only_admitted_boundary_can_refute(self):
        pair, plan, _ = _cases(_GUARD)[0]
        compiler = kernel.basis.with_mathlib(LEAN)
        dependencies = (*solver_witness.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {module}\n" for module in dependencies) + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, expected in (
                ("omitted empty sum", _REFERENCE, _SUBMISSION, ("different", (1, 1, 0), None)),
                ("same constraint", _REFERENCE, _SUBMISSION.replace("p.width i > 0 → ", ""),
                 ("unknown", (1, 1, None), None)),
                ("inadmissible", _REFERENCE.replace("0 ≤ d.unit", "∀ i, 0 < p.width i"), _SUBMISSION,
                 ("unknown", (1, 0, None), None)),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    trial = solver_witness.trial(ref, pair, 0, plan=plan)
                    source = header + ref + sub + trial + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, source, 1), expected)


if __name__ == "__main__":
    unittest.main()
