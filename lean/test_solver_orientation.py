"""Changing a hidden coordinate or an infeasible plan gives no certificate."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_orientation as strategy


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "Option (Fin p.n)"}
_REF = """
namespace WholeReference
structure Parameter where
  n : Nat
  m : Nat
abbrev Node (p : Parameter) := Option (Fin p.n)
structure Input (p : Parameter) where
  group : Fin p.n → Fin p.m
  qty : Fin p.n → ℝ
  count : Nat
  cap : ℝ
  arc : Node p → Node p → ℝ
  inner : Fin p.n → Fin p.n → ℝ
abbrev Plan (p : Parameter) := (Node p × Node p) → ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.cap ∧ (∀ i, 0 < d.qty i) ∧
    (∀ j, (∃ i, d.group i = j) ∧ (1:ℝ) + 0 ≤ d.cap) ∧
    (∀ i j, i ≠ j → d.arc i j = d.arc j i) ∧
    (∀ i j : Fin p.n, i ≠ j → d.group i ≠ d.group j)
  feasible := fun _ _ => True
  observe := fun _ x e => match e.2 with | some _ => x e | none => 0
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
  feasible := fun _ x => (∀ i j, x (i,j) = x (j,i)) ∧
    ∀ i, x (some i,none) = 2
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class OrientationTests(unittest.TestCase):
    def test_selector(self):
        self.assertTrue(strategy.applicable(_REF, _HINT))
        self.assertFalse(strategy.applicable(_REF, dict(_HINT, observe="(Prod.fst x)")))
        self.assertFalse(strategy.applicable(_REF.replace("cap : ℝ", "cap : Nat"), _HINT))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_missing_reverse(self):
        modules = (*strategy.IMPORTS, "Mathlib.Data.Real.Basic", "GraphTransfer", "PlanGraph", "Pilot")
        prefix = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        prefix += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for label, ref, sub, result in (
                    ("masked", _REF, _SUB, ("different", (1, 1, 0), None)),
                    ("both directions", _REF.replace("| none => 0", "| none => x e"), _SUB,
                     ("unknown", (1, 1, None), None)),
                    ("infeasible", _REF, _SUB.replace("= 2", "= 1"), ("unknown", (1, 1, None), None)),
                    ("inadmissible", _REF.replace("0 < d.cap", "1 < d.cap"), _SUB,
                     ("unknown", (1, 0, None), None))):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = prefix + ref + sub + strategy.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), result)


if __name__ == "__main__":
    unittest.main()
