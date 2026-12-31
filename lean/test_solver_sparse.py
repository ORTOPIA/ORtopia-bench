"""Projection witnesses must survive admission and all lift checks."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_search, solver_sparse

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
REF = """
namespace WholeReference
structure Parameter where
  n : Nat
inductive State where
  | visible | hidden
  deriving DecidableEq
structure Input (p : Parameter) where
  mode : Fin p.n → State
structure Plan (p : Parameter) where
  a : Fin p.n → ℝ
  b : Fin p.n → ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => ∀ i, x.b i = 0
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (_ : GParam) := ℝ
"""
SUB = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p × ℝ
  accepts := fun _ => True
  feasible := fun d x => ∀ i, d.mode i = .visible → x.1.b i = 0
  observe := fun _ x => x.1
  value := fun _ _ => 0
  sense := .min
"""
MODEL = {"raw_type": "((GPlan p) × (ℝ))", "observe": "(Prod.fst x)"}


class SparseTest(unittest.TestCase):
    def test_field_choice_and_scope(self):
        def cases(r, c):
            return list(solver_sparse.proposals(r, c, "⟨1⟩", "⟨(fun _ => (by constructor))⟩"))
        ps = cases(REF, dict(MODEL, feasible="#exit"))
        self.assertIn("WholeReference.State.hidden", ps[0][0][1])
        self.assertEqual(ps[0][1], "exact ⟨⟨(fun _ => 0), (fun _ => 1)⟩, 0⟩")
        self.assertNotIn("#exit", repr(ps))
        self.assertFalse(cases(REF, dict(MODEL, observe="x")))
        self.assertFalse(cases(REF.replace("Raw := fun _ => Plan p", "Raw := fun _ => Unit"), MODEL))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_legal_and_illegal_states(self):
        head = ("import Mathlib.Data.Real.Basic\nimport PlanGraph\nimport GraphTransfer\n"
                "import Pilot\n" + kernel.OPTIONS)
        compiler = kernel.basis.with_mathlib(LEAN)
        previous = {"separation": {"completed": 1, "admitted_indices": [0]}}
        with tempfile.TemporaryDirectory() as tmp, proof_limits.proof_window():
            core = kernel._core(LEAN, Path(tmp))
            for name, ref, sub, expected in (
                ("missing equality", REF, SUB, "different"),
                ("same equality", REF, SUB.replace("d.mode i = .visible → ", ""), "unknown"),
                ("hidden not allowed", REF.replace("fun _ => True", "fun d => ∀ i, d.mode i = .visible"),
                 SUB, "unknown"),
            ):
                with self.subTest(name=name):
                    status, trace = solver_search.separate(kernel._proof_result, compiler, core,
                        head + ref + sub, ref, MODEL, 1, previous=previous)
                    self.assertNotIn("issue", trace)
                    self.assertEqual(trace["profiles"], ["branch-coordinate"])
                    self.assertEqual(status, expected, trace)


if __name__ == "__main__":
    unittest.main()
