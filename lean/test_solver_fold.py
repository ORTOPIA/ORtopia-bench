"""Positive and adversarial transfer checks with renamed finite axes."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_fold


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  paths : Nat
  length : Nat
structure Input (p : Parameter) where
  gap : Fin p.paths → Fin p.length → Nat
structure Plan (p : Parameter) where
  release : Fin p.length → Int

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun _ _ => True
  observe := fun _ x => x
  value := fun d x =>
    (∑ s : Fin p.paths, ∑ j : Fin p.length,
      sSup (Set.range (fun k : Fin p.length =>
        if k ≤ j then
          (∑ i : Fin p.length, if i.val + 1 = k.val then (x.release i : ℝ) else 0) +
          (∑ i : Fin p.length, if k ≤ i ∧ i ≤ j then (d.gap s i : ℝ) else 0)
        else 0))) / (p.paths : ℝ)
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
def gold := WholeReference.model
"""

_SUBMISSION = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p × (Fin p.paths → Fin p.length → ℤ)
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ s (j : Fin p.length), j.val = 0 → x.2 s j = (d.gap s j : ℤ)) ∧
    (∀ s (j : Fin p.length), j.val + 1 < p.length →
      (if h : j.val + 1 < p.length then x.2 s ⟨j.val+1,h⟩ else 0) =
      max (x.1.release j) (x.2 s j) +
      ((if h : j.val + 1 < p.length then d.gap s ⟨j.val+1,h⟩ else 0) : ℤ))
  observe := fun _ x => x.1
  value := fun d x => (∑ s, ∑ j, (x.2 s j : ℝ)) / (p.paths : ℝ)
  sense := .min
"""


class FoldProofTest(unittest.TestCase):
    def test_match_by_type(self):
        candidate = {"observe": "(Prod.fst x)", "feasible": "max #exit"}
        self.assertTrue(solver_fold.applicable(_REFERENCE, candidate))
        self.assertFalse(solver_fold.applicable(_REFERENCE.replace("sSup", "sInf"), candidate))
        self.assertNotIn("#exit", solver_fold.source(_REFERENCE, candidate))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_eliminate_private_recurrence(self):
        compiler = kernel.basis.with_mathlib(LEAN)
        header = "".join(f"import {m}\n" for m in (*solver_fold.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot"))
        body = solver_fold.source(_REFERENCE, {})
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, sub, status in (
                ("renamed axes", _SUBMISSION, "equivalent"),
                ("bad initial time", _SUBMISSION.replace("= (d.gap s j : ℤ)", "= 0"), "unknown"),
                ("wrong transition", _SUBMISSION.replace("max (", "min ("), "unknown"),
                ("wrong average", _SUBMISSION.replace("/ (p.paths : ℝ)", "/ (p.paths + 1 : ℝ)"), "unknown"),
            ):
                with self.subTest(name=name):
                    source = header + kernel.OPTIONS + _REFERENCE + sub + body
                    self.assertEqual(kernel._proof_result(compiler, core, source), (status, None, None))


if __name__ == "__main__":
    unittest.main()
