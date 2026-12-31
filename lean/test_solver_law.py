"""Kernel tests for rational paths, padding, and zero-probability histories."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_law as strategy


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"raw_type": "(GPlan p)", "observe": "x", "value": "sSup {z | z = tsum f}"}
_REFERENCE = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  horizon : Nat
  ceiling : ℚ
structure Input (_ : Parameter) where
  stock : ℚ
  target : ℚ
  penalty : ℚ
abbrev I (p : Parameter) := Fin (p.horizon+1)
abbrev A (p : Parameter) := {a : ℚ // 0 ≤ a ∧ a ≤ p.ceiling}
abbrev W (p : Parameter) := I p → A p
abbrev H {p : Parameter} (i : I p) := Fin i.val → A p
abbrev Dec (p : Parameter) := (i : I p) → H i → ℚ
def history {p : Parameter} (w : W p) (i : I p) : H i :=
  fun j => w ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
def agg {α : Type} (f : α → ℝ) := sSup {r | ∃ S : Finset α, r = ∑ i in S, f i}
def model (p : Parameter) : ModelJudge.Model (Input p) (Dec p) ℝ where
  Raw := fun _ => Dec p
  accepts := fun d => 0 < p.ceiling ∧ 0 < d.penalty ∧ 0 ≤ d.stock
  feasible := fun d x =>
    (∀ i h, 0 ≤ x i h ∧ x i h ≤ p.ceiling) ∧ (∀ h, d.stock ≤ x 0 h) ∧
    ∀ (w : W p) s t, (s : I p).val+1 = (t : I p).val →
      x s (history w s) - (w s).val ≤ x t (history w t)
  observe := fun _ x => x
  value := fun d x => sSup {z | ∃ f : W p → ℝ,
    ((∀ w, 0 ≤ f w) ∧ (∀ S : Finset (W p), (∑ w in S, f w) ≤ 1) ∧ agg f = 1 ∧
      (∀ i, agg (fun w => f w * ((w i).val : ℝ)) = (d.target : ℝ)) ∧
      ∀ i j : I p, i.val+1 = j.val → ∀ h : H j,
        agg (fun w => if history w j = h then f w * ((w j).val : ℝ) else 0) =
        agg (fun w => if history w j = h then f w * ((w i).val : ℝ) else 0)) ∧
    z = agg (fun w => f w * ∑ i, let a := x i (history w i); ((d.penalty * max ((w i).val - a) 0 + max (a - (w i).val) 0 : ℚ) : ℝ))}
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Dec
def gold := WholeReference.model
"""

_STREAM = """
open WholeReference
abbrev PaddedLawPath (p : GParam) := ℕ → A p
def seen {p : GParam} (w : PaddedLawPath p) (i : I p) : H i := fun j => w j.val
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ (t : I p) h, t.val = 0 → d.stock ≤ x t h) ∧ (∀ i h, 0 ≤ x i h ∧ x i h ≤ p.ceiling) ∧
    ∀ (w : PaddedLawPath p) (t s : I p), s.val+1 = t.val →
      x t (fun j => w j.val) - (x s (fun j => w j.val) - (w s.val).val) ≥ 0
  observe := fun _ x => x
  value := fun d x => sSup {z | ∃ f : PaddedLawPath p → ℝ,
    (∀ w, 0 ≤ f w) ∧ (∑' w, f w) = 1 ∧
    (∀ w, (∃ j, p.horizon+1 ≤ j ∧ (w j).val ≠ 0) → f w = 0) ∧
    (∀ i : I p, (∑' w, f w * ((w i.val).val : ℝ)) = (d.target : ℝ)) ∧
    (∀ (u : PaddedLawPath p) (t : I p), 1 ≤ t.val →
      let event := fun w : PaddedLawPath p => ∀ j : Fin t.val, w j.val = u j.val
      let prob := ∑' w, if event w then f w else 0
      prob > 0 → (∑' w, if event w then f w * ((w t.val).val : ℝ) else 0) =
        ((u (t.val-1)).val : ℝ) * prob) ∧
    z = ∑' w, f w * ∑ i : I p, let a := (x i (seen w i) : ℝ); let b := ((w i.val).val : ℝ);
        (d.penalty : ℝ) * max (b-a) 0 + max (a-b) 0}
  sense := .min
"""


class LawTest(unittest.TestCase):
    def test_scope(self):
        self.assertTrue(strategy.applicable(_REFERENCE, _HINT))
        self.assertFalse(strategy.applicable(_REFERENCE, dict(_HINT, observe="(Prod.fst x)")))
        self.assertFalse(strategy.applicable(_REFERENCE, dict(_HINT, value="0")))
        self.assertFalse(strategy.applicable(_REFERENCE.replace("target : ℚ", "target : ℝ"), _HINT))
        proof = strategy.source(_REFERENCE, dict(_HINT, value="sSup (tsum f)\n#exit"))
        self.assertIn("d.penalty", proof)
        self.assertNotIn("#exit", proof)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_kernel(self):
        modules = (*strategy.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        prefix = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        prefix += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        proof = strategy.source(_REFERENCE, _HINT)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, sub, expected in (
                ("zero padding", _STREAM, "equivalent"),
                ("wrong guard", _STREAM.replace("prob > 0", "prob > 1"), "unknown"),
                ("wrong cost", _STREAM.replace("max (b-a)", "max (a-b)"), "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    source = prefix + _REFERENCE + sub + proof
                    self.assertEqual(kernel._proof_result(compiler, core, source, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
