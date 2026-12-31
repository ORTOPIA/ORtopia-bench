"""Lane-wise and aggregated release constraints with a public schedule."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_spec_lane


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REFERENCE = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  extra : Nat
  tracks : Nat
abbrev Item (p : Parameter) := Fin (p.extra + 1)
abbrev Track (p : Parameter) := Fin p.tracks
structure Plan (p : Parameter) where
  routed : Item p → Track p → Bool
  move : Item p → Item p → Track p → Bool
  assigned : Item p → Item p → Bool
private def flag (a : Bool) : ℝ := if a then 1 else 0
private def count {p : Parameter} (x : Plan p) (i v : Item p) :=
  ∑ j, flag (x.move i v j)
private def rank {p : Parameter} (x : Plan p) (i : Item p) :=
  ∑ j : Item p, ((j.val : ℝ)+1) * flag (x.assigned i j)
def model (p : Parameter) : ModelJudge.Model Unit (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun _ x =>
    (∀ v, (∑ j, flag (x.routed v j)) = 1) ∧
    (∀ v, (∑ i, count x i v) ≤ 1) ∧
    (∀ i v j, i < v → x.move i v j = false) ∧
    (∀ v j, (∑ i, flag (x.move i v j)) ≤ flag (x.routed v j)) ∧
    (∀ k v i j, k < v → v ≤ i → flag (x.routed k j) + flag (x.routed v j) + count x i v - 2 ≤
      ∑ a, if k ≤ a ∧ a < i then count x a k else 0) ∧
    (∀ i v, v < i → 1 - ((p.extra : ℝ)+1) * (1-count x i v) ≤ rank x i - rank x v)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput (_ : GParam) := Unit
abbrev GPlan := WholeReference.Plan
def gold (p : GParam) := WholeReference.model p
"""
_SUBMISSION = """
def submitted (p : GParam) : ModelJudge.Model Unit (GPlan p) ℝ where
  Raw := fun _ => GPlan p × ℝ × ℝ
  accepts := fun _ => True
  feasible := fun _ y =>
    let x := y.1
    (∀ v, (∑ j, (if x.routed v j then (1:Nat) else 0)) = 1) ∧
    (∀ v, (∑ i, ∑ j, if x.move i v j then (1:Nat) else 0) ≤ 1) ∧
    (∀ i v j, i < v → x.move i v j = false) ∧
    (∀ i v j, (if x.move i v j then (1:ℝ) else 0) ≤ (if x.routed v j then (1:ℝ) else 0)) ∧
    (∀ i v k j, k < v →
      (if x.move i v j then (1:ℝ) else 0) + (if x.routed k j then (1:ℝ) else 0) - 1 ≤
        ∑ a, if a < i then (if x.move a k j then (1:ℝ) else 0) else 0) ∧
    (∀ i v j, v < i → 1 - ((p.extra : ℝ)+1)*(1 - if x.move i v j then (1:ℝ) else 0) ≤
      (∑ b : WholeReference.Item p, ((b.val : ℝ)+1) * (if x.assigned i b then (1:ℝ) else 0)) -
      (∑ b : WholeReference.Item p, ((b.val : ℝ)+1) * (if x.assigned v b then (1:ℝ) else 0))) ∧
    0 ≤ y.2.1 ∧ 0 ≤ y.2.2
  observe := fun _ x => x.1
  value := fun _ _ => 0
  sense := .min
"""


class SolverSpecLaneTest(unittest.TestCase):
    def test_structural_selection(self):
        compiled = {"observe": "(Prod.fst x)", "feasible": _SUBMISSION + "\n#exit"}
        self.assertTrue(solver_spec_lane.applicable(_REFERENCE, compiled))
        self.assertNotIn("#exit", solver_spec_lane.source(_REFERENCE, compiled))
        self.assertFalse(solver_spec_lane.applicable(_REFERENCE, dict(compiled, observe="x")))
        self.assertFalse(solver_spec_lane.applicable(_REFERENCE, dict(compiled, raw_type="GPlan p × ℝ")))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_transfers(self):
        modules = (*solver_spec_lane.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {module}\n" for module in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("per track", _SUBMISSION, "equivalent"),
            ("multiple releases", _SUBMISSION.replace("else 0) ≤ 1", "else 0) ≤ 2"), "unknown"),
            ("different cost", _SUBMISSION.replace("fun _ _ => 0", "fun _ _ => 1"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for label, sub, status in cases:
                with self.subTest(label=label):
                    body = solver_spec_lane.source(_REFERENCE, {"observe": "(Prod.fst x)", "feasible": sub})
                    text = header + _REFERENCE + sub + body
                    self.assertEqual(kernel._proof_result(compiler, core, text), (status, None, None))


if __name__ == "__main__":
    unittest.main()
