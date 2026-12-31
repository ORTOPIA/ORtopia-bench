"""Consecutive inventory, counted visits and exclusion of node zero."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_passes


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  sites : Nat
  slots : Nat
abbrev Node (p : Parameter) := Fin (p.sites + 1)
abbrev Slot (p : Parameter) := Fin p.slots
structure Plan (p : Parameter) where
  selected : Node p → Slot p → Bool
  count : Node p → Slot p → Nat
  stock : Slot p → ℝ
private def previous {p : Parameter} (d : ℝ) (x : Plan p) (t : Slot p) : ℝ :=
  if t.val = 0 then d else x.stock ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩
def model (p : Parameter) : ModelJudge.Model ℝ (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ t, x.stock t = previous d x t + (∑ i, (x.count i t : ℝ))) ∧
    (∀ (s : Finset (Node p)) j t, 0 ∉ s → 2 ≤ s.card → j ∈ s →
      (x.count j t : ℝ) ≤ (if x.selected j t then (1 : ℝ) else 0))
  observe := fun _ x => x
  value := fun _ x => ∑ t, ∑ i, (x.count i t : ℝ)
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput (_ : GParam) := ℝ
abbrev GPlan := WholeReference.Plan
def gold (p : GParam) := WholeReference.model p
"""

_SUBMISSION = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ s : Finset (WholeReference.Node p), (Finset.card s ≥ 2 ∧ ∀ i ∈ s, Fin.val i > 0) →
      ∀ j ∈ s, ∀ t, x.count j t ≤ (if x.selected j t then (1 : Nat) else 0)) ∧
    (∀ t, x.stock t = (if t.val = 0 then d else ∑ u : WholeReference.Slot p,
      if u.val + 1 = t.val then x.stock u else 0) + (∑ i, (x.count i t : ℝ)))
  observe := fun _ x => x
  value := fun _ x => ∑ i, ∑ t, (x.count i t : ℝ)
  sense := .min
"""


class SolverPassesTest(unittest.TestCase):
    def test_selection(self):
        compiled = {"observe": "x", "feasible": _SUBMISSION + "\n#exit"}
        self.assertTrue(solver_passes.applicable(_REFERENCE, compiled))
        self.assertNotIn("#exit", solver_passes.source(_REFERENCE, compiled))
        self.assertFalse(solver_passes.applicable(_REFERENCE, dict(compiled, observe="x.1")))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_transfers(self):
        modules = (*solver_passes.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {module}\n" for module in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("transposed sums", _SUBMISSION, "equivalent"),
            ("wrong period", _SUBMISSION.replace("u.val + 1", "u.val + 2"), "unknown"),
            ("includes singletons", _SUBMISSION.replace("card s ≥ 2", "card s ≥ 1"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for label, sub, status in cases:
                with self.subTest(label=label):
                    body = solver_passes.source(_REFERENCE, {"observe": "x", "feasible": sub})
                    result = kernel._proof_result(compiler, core, header + _REFERENCE + sub + body)
                    self.assertEqual(result, (status, None, None))


if __name__ == "__main__":
    unittest.main()
