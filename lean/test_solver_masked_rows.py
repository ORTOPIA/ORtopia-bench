"""Test the distinction between initial and first completed states."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_masked_rows


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REF = """
namespace WholeReference
abbrev Parameter := Nat
abbrev Index (p : Parameter) := Fin p
abbrev Label (p : Parameter) := Fin (p+1)
structure Input (p : Parameter) where
  length : Index p → ℝ
structure Plan (p : Parameter) where
  start : Label p → ℝ
  finish : Label p → Label p → ℝ
  active : Label p → Index p → Index p → Bool
private def bit (b : Bool) : ℝ := if b then 1 else 0
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => 1 ≤ p
  feasible := fun d x =>
    x.start 0 = 0 ∧ (∀ b, x.finish b 0 = 0) ∧
    ∀ b (i j : Index p), x.start i.castSucc + bit (x.active b i j) * d.length j ≤ x.finish b i.succ
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_SUB = """
open scoped BigOperators
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p × ℕ × (Fin (p+1) → Fin (p+1) → Fin p → ℕ) × ℕ
  accepts := fun _ => True
  feasible := fun d y =>
    (∀ b (i j : Fin p), y.2.2.1 b (Fin.castSucc i) j = if y.1.active b i j then 1 else 0) ∧
    ∀ b (i : Fin (p+1)), i.val < p →
      y.1.finish b i ≥ y.1.start i + ∑ j : Fin p, d.length j * (y.2.2.1 b i j : ℝ)
  observe := fun _ y => y.1
  value := fun _ _ => 0
  sense := .min
"""


class SolverMaskedRowsTest(unittest.TestCase):
    def test_selector(self):
        compiled = {"observe": "(Prod.fst x)", "feasible": _SUB + "\n#exit"}
        self.assertTrue(solver_masked_rows.applicable(_REF, compiled))
        self.assertNotIn("#exit", solver_masked_rows.trial(_REF, compiled))
        self.assertFalse(solver_masked_rows.applicable(_REF, dict(compiled, observe="x")))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_rows(self):
        modules = (*solver_masked_rows.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        shifted = _SUB.replace("i.val < p →", "0 < i.val → i.val < p →")
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for sub, status, index in ((_SUB, "different", 0), (shifted, "unknown", None)):
                compiled = {"observe": "(Prod.fst x)", "feasible": sub}
                trial = solver_masked_rows.trial(_REF, compiled)
                result = kernel._proof_result(compiler, core, header + _REF + sub + trial + "end\n", 1)
                self.assertEqual(result, (status, (1, 1, index), None))
