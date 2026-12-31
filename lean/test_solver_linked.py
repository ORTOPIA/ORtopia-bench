"""Certified positive and negative cases for guarded and linked rows."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_linked


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_GUARD = """
namespace WholeReference
def model (n : ℕ) : ModelJudge.Model (Fin n → Bool) (Fin n → ℝ) ℝ where
  Raw := fun _ => Fin n → ℝ
  accepts := fun _ => True
  feasible := fun d x => ∀ i, if d i then -1 ≤ x i ∧ x i ≤ 1 else x i = 0
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .max
end WholeReference
def gold (n : ℕ) := WholeReference.model n
"""

_SPLIT = """
def submitted (n : ℕ) : ModelJudge.Model (Fin n → Bool) (Fin n → ℝ) ℝ where
  Raw := fun _ => Fin n → ℝ
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i, d i = false → x i = 0) ∧ (∀ i, d i = true → x i ≤ 1) ∧
    (∀ i, d i = true → 0 - 1 ≤ x i)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .max
"""

_LINK = """
open scoped BigOperators
namespace WholeReference
abbrev Pair (α : Type) := {w : α × α // True}
structure Plan (n : ℕ) where
  slot : Fin (n+1) → Bool → Fin n → Bool
  arc : Fin (n+1) → Pair Bool → Pair (Fin n) → Bool
private def mark (b : Bool) : ℝ := if b then 1 else 0
def model (n : ℕ) : ModelJudge.Model Unit (Plan n) ℝ where
  Raw := fun _ => Plan n
  accepts := fun _ => True
  feasible := fun _ x =>
    (∀ t q, (∑ i, mark (x.slot t q i)) = 1) ∧
    (∀ t a, (∑ e, mark (x.arc t a e)) = 1) ∧
    (∀ t i, (∑ q, mark (x.slot t q i)) = ∑ q, mark (x.slot 0 q i)) ∧
    (∀ t a i, (∑ e, if e.val.1 = i then mark (x.arc t a e) else 0) = mark (x.slot t a.val.1 i))
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
def gold (n : ℕ) := WholeReference.model n
"""

_REDUCED = """
def submitted (n : ℕ) : ModelJudge.Model Unit (WholeReference.Plan n) ℝ where
  Raw := fun _ => WholeReference.Plan n
  accepts := fun _ => True
  feasible := fun _ x =>
    (∀ t q, (∑ i, if x.slot t q i then (1 : ℝ) else 0) = 1) ∧
    (∀ t s i, (t.val > 0 ∧ s.val = 0) →
      (∑ q, if x.slot t q i then (1 : ℝ) else 0) = ∑ q, if x.slot s q i then (1 : ℝ) else 0) ∧
    (∀ t a i, (∑ e, if e.val.1 = i then (if x.arc t a e then (1 : ℝ) else 0) else 0) =
      (if x.slot t a.val.1 i then 1 else 0))
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class SolverLinkedTest(unittest.TestCase):
    def test_detects_without_inserting_candidate_text(self):
        for ref, sub in ((_GUARD, _SPLIT), (_LINK, _REDUCED)):
            compiled = {"feasible": sub + "\n#exit"}
            self.assertTrue(solver_linked.applicable(ref, compiled))
            self.assertNotIn("#exit", solver_linked.source(ref, compiled))
        self.assertFalse(solver_linked.applicable("", {}))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_transfers(self):
        modules = (*solver_linked.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("both branches", _GUARD, _SPLIT, "equivalent"),
            ("wrong branch", _GUARD, _SPLIT.replace("false", "true"), "unknown"),
            ("wrong lower bound", _GUARD, _SPLIT.replace("0 - 1", "0 - 2"), "unknown"),
            ("partition", _LINK, _REDUCED, "equivalent"),
            ("different projection", _LINK, _REDUCED.replace("e.val.1", "e.val.2"), "unknown"),
            ("wrong total", _LINK, _REDUCED.replace("0) = 1)", "0) = 2)"), "unknown"),
            ("wrong origin", _LINK, _REDUCED.replace("s.val = 0", "s.val = 1"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, status in cases:
                with self.subTest(name=name):
                    body = solver_linked.source(ref, {"feasible": sub})
                    result = kernel._proof_result(compiler, core, header + ref + sub + body)
                    self.assertEqual(result, (status, None, None))


if __name__ == "__main__":
    unittest.main()
