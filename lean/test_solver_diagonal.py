"""Check singleton probes with and without a valid diagonal restriction."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import proof_limits
from whole import general_kernel as kernel, solver_diagonal, solver_search

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
BASE = """
namespace WholeReference
structure Parameter where
  n : Nat
structure Input (p : Parameter) where
  length : Fin p.n → Fin p.n → ℝ
  ceiling : ℝ
structure Plan (p : Parameter) where
  fallback : Fin p.n → Bool
  selected : Fin p.n → Bool
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    ∀ i j, d.length i j > d.ceiling → (x.selected i = false ∨ x.selected j = false)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (_ : GParam) := ℝ
"""
TEST = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x => ∀ i j, (i < j ∧ d.length i j > d.ceiling) →
    (x.selected i = false ∨ x.selected j = false)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""
COMPILED = dict(observe="x", feasible="((v12 < v17) ∧ x) #exit")


class AllPairsTests(unittest.TestCase):
    def test_source_is_not_spliced(self):
        records = [("⟨1⟩", ["(fun _ _ => 1)", "1"])]
        options = list(solver_diagonal.proposals(BASE, COMPILED, records))
        self.assertEqual(len(options), 2)
        self.assertNotIn("#exit", repr(options))
        self.assertEqual(options[0][0][1], "⟨(fun _ _ => 1), 0⟩")
        self.assertFalse(list(solver_diagonal.proposals(BASE, dict(COMPILED, observe="x.1"), records)))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_threshold(self):
        head = ("import Mathlib.Data.Real.Basic\nimport PlanGraph\nimport GraphTransfer\n"
                "import Pilot\n" + kernel.OPTIONS)
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as tmp, proof_limits.proof_window():
            core = kernel._core(LEAN, Path(tmp))
            for name, ref, sub, expected in [
                ("strict pairs", BASE, TEST, "different"),
                ("both all pairs", BASE, TEST.replace("i < j ∧ ", ""), "unknown"),
                ("zero diagonal", BASE.replace("fun _ => True", "fun d => ∀ i, d.length i i = 0"),
                 TEST, "unknown"),
            ]:
                # Replay a priority hint even when the new domain excludes
                # it. Only the fresh Lean check may establish admission.
                with self.subTest(name=name), patch.object(solver_diagonal.inputs, "candidates",
                        return_value=[("⟨1⟩", "⟨(fun _ _ => 1), 1⟩")]):
                    previous = {"separation": {"completed": 1, "admitted_indices": [0]}}
                    status, trace = solver_search.separate(kernel._proof_result, compiler, core,
                        head + ref + sub, ref, COMPILED, 1, previous=previous)
                    self.assertEqual(trace.get("profiles"), ["diagonal-pair"])
                    self.assertNotIn("issue", trace)
                    self.assertEqual(status, expected, trace)


if __name__ == "__main__":
    unittest.main()
