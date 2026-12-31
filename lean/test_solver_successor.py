"""Check Successor graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_successor as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": "Prod.snd .pieces .val+1 else (False)"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
private abbrev Packed (p : GParam) := (ProdId p → Bool) × ((n : Nest p) → Piece n → Bool) ×
  ℝ × (ProdId p → ℝ) × ((n : Nest p) → Piece n → ℝ) × ((n : Nest p) → Piece n → ℝ) ×
    (ProdId p → (n : Nest p) → Piece n → ℝ)
private def unpack {p : GParam} (t : Packed p) : Raw p :=
  ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1,t.2.2.2.2.2.2⟩
private def bounds (w u : ℝ) (b : Bool) (z : ℝ) :=
  z ≥ 0 ∧ z ≤ w ∧ z ≤ (if b then u else 0) ∧ z ≥ w - (if b then 0 else u)
private def existsAfter {m : Nat} (k : Fin m) : Prop :=
  if h : k.val+1 < m then (fun _ : Fin m => True) ⟨_,h⟩ else False
private def after {m : Nat} (x : Fin m → ℝ) (k : Fin m) : ℝ :=
  if h : k.val+1 < m then x ⟨_,h⟩ else 0

def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => Packed p
  accepts := fun _ => True
  feasible := fun d t =>
    let x := unpack t
    (∀ i, bounds x.w (1/d.c) (x.picked i) (x.xt i)) ∧
    (∀ n k, bounds x.w (1/d.c) (x.level n k) (x.yt n k)) ∧
    (∀ n k, 0 ≤ x.zt n k ∧ x.zt n k ≤ x.w) ∧
    (∀ i n k, 0 ≤ x.st i n k ∧ x.st i n k ≤ x.w) ∧
    (1 / (d.c + ∑ n, ∑ k, d.d n k) ≤ x.w ∧ x.w ≤ 1 / d.c) ∧
    d.c*x.w + (∑ n, ∑ k, d.d n k*x.zt n k) = 1 ∧
    (∀ n, d.outside n*x.w + (∑ i, if d.included i n then d.alpha i n*d.utility i*x.xt i else 0) =
      d.lower n*x.w + ∑ k, d.delta n k*x.zt n k) ∧
    (∀ n (k : Piece n), existsAfter k → after (x.yt n) k ≤ x.yt n k) ∧
    (∀ n (k : Piece n), existsAfter k → x.yt n k ≤ x.zt n k) ∧
    (∀ n (k : Piece n), (if h : k.val+1 < p.pieces n then
      existsAfter (m:=p.pieces n) ⟨_,h⟩ else False) → after (x.zt n) k ≤ x.yt n k) ∧
    (∀ i n k, x.st i n k ≤ x.xt i ∧ x.st i n k ≤ x.zt n k ∧
      x.xt i + x.zt n k - x.w ≤ x.st i n k) ∧
    (∀ r, (∑ i, d.weight r i*x.xt i) ≤ d.bound r*x.w)
  observe := fun _ t => t.1
  value := fun d t =>
    let x := unpack t
    (∑ i, ∑ n, d.a i n*x.xt i) + ∑ i, ∑ n, ∑ k, d.b i n k * x.st i n k
  sense := .max
"""


class SuccessorTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/08_finance_business"
                  / "Retail-Assortment-With-Overlapping-Product-Groups_POM(UTD-24)_2024")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertTrue(strategy.applicable(ref, dict(_HINT, feasible=_HINT["feasible"].replace("(False)", "False"))))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, feasible="Prod.snd .pieces else (False)")))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0095", LEAN, folder, core)
            for label, sub, expected in (
                    ("two successors", _SUB, "equivalent"),
                    ("wrong scaling", _SUB.replace("then u else 0", "then 0 else u"), "unknown"),
                    ("reversed order", _SUB.replace("after (x.yt n) k ≤", "after (x.yt n) k ≥"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
