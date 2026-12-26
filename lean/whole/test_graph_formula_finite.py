"""Lean regressions for the finite-coordinate proof steps used by formula submissions."""
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from whole import basis, graph_formula


LEAN = os.environ.get("LEAN_BIN") or shutil.which("lean")


@unittest.skipUnless(LEAN, "requires Lean 4.8 and Mathlib")
class FiniteFormulaProofs(unittest.TestCase):
    def test_selector_order_and_masked_weights(self):
        source = """
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Ineq
open scoped BigOperators
noncomputable section
""" + graph_formula._NATIVE_FINITE + graph_formula._NATIVE_PRODUCTS + """
theorem cell_order (f : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, if (2 : Fin 3) = i ∧ (1 : Fin 3) = j then f i j else 0) = f 2 1 := by
  simp only [graphCell]

theorem asymmetric :
    (∑ i : Fin 3, ∑ j : Fin 3, if (2 : Fin 3) = i ∧ (1 : Fin 3) = j
      then (if i = 2 then (1 : ℝ) else 0) else 0) ≠ 0 := by
  rw [graphCell (m := 3) (n := 3) 2 1 (fun i _ => if i = 2 then 1 else 0)]
  simp

theorem cell_predicate {m n : ℕ} (a : Fin m) (b : Fin n) (F : Fin m → Fin n → Prop) :
    (∀ i j, a = i ∧ b = j → F i j) ↔ F a b := by
  simp only [graphForallCell]

theorem filtered_weight {n : ℕ} (w : ℝ) (a b : Fin n → Bool) :
    w * (∑ i, if a i then (if b i then (1 : ℝ) else 0) else 0) =
    ∑ i, if b i = true ∧ a i = true then w else 0 := by
  simp only [Finset.mul_sum, graphSelectCostFilter]

theorem grouped (a b : Bool) :
    (((if a then (1 : ℝ) else 0) ≤ (if b then (1 : ℝ) else 0)) ∧
      ((if b then (1 : ℝ) else 0) = 0)) ↔
    ((a = true → b = true) ∧ b = false) := by
  simp only [graphBitLe, graphBitOff]

theorem sources_and_sinks {m n : ℕ}
    (f : Sum (Fin m) (Fin n) → Prop) :
    (∀ u, f u) ↔ (∀ h, f (.inl h)) ∧ (∀ i, f (.inr i)) := by
  simp only [graphSumNodes]

theorem mask_difference {n : ℕ} (f : Fin n → ℝ) (a b : Fin n → Bool) :
    (∑ i, ((if a i then (1 : ℝ) else 0) - (if b i then 1 else 0)) * f i) =
    (∑ i, if a i then f i else 0) - (∑ i, if b i then f i else 0) := by
  simp only [sub_mul, graphMask, Finset.sum_sub_distrib]

theorem product_truth (a b : Bool) :
    (if a then (1 : ℝ) else 0) * (if b then (1 : ℝ) else 0) =
    (if b && a then (1 : ℝ) else 0) := by
  simp only [graphProduct, Bool.and_eq_true]
"""
        names = ["cell_order", "asymmetric", "cell_predicate", "filtered_weight", "grouped"]
        names += ["sources_and_sinks", "mask_difference", "product_truth"]
        source += "\n".join("#print axioms " + name for name in names)
        with tempfile.TemporaryDirectory() as path:
            output = basis.rows.run_lean(basis.with_mathlib(LEAN), Path(path), ["--stdin"], source)
        basis.rows.audit(output, names)


if __name__ == "__main__":
    unittest.main()
