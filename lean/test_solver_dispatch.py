"""Resource ceilings inside and outside a possibly empty universal quantifier."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_dispatch


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REF = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  blocks : Nat
  lanes : Nat
  checks : Nat
structure Input (p : Parameter) where
  level : Fin p.lanes → ℝ
  period : ℝ
structure Plan (p : Parameter) where
  mark : Fin p.lanes → Fin p.blocks → Bool
  gain : Fin p.lanes → ℝ
private def point (f : Bool) : ℝ := if f then 1 else 0
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.period ∧ 0 < p.blocks ∧ ∀ i, d.level i ≤ 7
  feasible := fun d x =>
    (∀ i, x.gain i ≤ ∑ j, point (x.mark i j)) ∧
    (∀ i (_q : Fin p.checks), d.level i + x.gain i ≤ 7)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_SUB = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i, x.gain i ≤ ∑ j, if x.mark i j then (1 : ℝ) else 0) ∧
    (∀ i, d.level i + x.gain i ≤ 7)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class SolverDispatchTest(unittest.TestCase):
    def test_proposal_only_uses_reference(self):
        model = {"observe": "x", "feasible": _SUB + "\n#exit"}
        self.assertTrue(solver_dispatch.applicable(_REF, model))
        self.assertNotIn("#exit", solver_dispatch.trial(_REF, model))
        self.assertFalse(solver_dispatch.applicable(_REF, dict(model, observe="x.1")))
        self.assertFalse(solver_dispatch.applicable(_REF.replace(" + ", " - "), model))
        with self.assertRaises(ValueError):
            solver_dispatch.trial(_REF, model, -1)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_ceiling(self):
        modules = (*solver_dispatch.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        guarded = _SUB.replace("∀ i, d.level", "∀ i (_q : Fin p.checks), d.level")
        mandatory = _REF.replace("0 < p.blocks", "0 < p.blocks ∧ 0 < p.checks")
        global_limit = _REF.replace(" (_q : Fin p.checks)", "")
        cases = (
            ("empty checks", _REF, _SUB, ("different", (1, 1, 0), None)),
            ("same guard", _REF, guarded, ("unknown", (1, 1, None), None)),
            ("global ceiling", global_limit, _SUB, ("unknown", (1, 1, None), None)),
            ("outside domain", mandatory, _SUB, ("unknown", (1, 0, None), None)),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, expected in cases:
                with self.subTest(name=name):
                    proof = solver_dispatch.trial(ref, {"observe": "x", "feasible": sub})
                    result = kernel._proof_result(compiler, core, header + ref + sub + proof + "end\n", 1)
                    self.assertEqual(result, expected)


if __name__ == "__main__":
    unittest.main()
