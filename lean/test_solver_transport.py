"""Certified positive and negative cases for index sums with initial values and history."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_transport


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REF = """
open scoped BigOperators
namespace WholeReference
abbrev Plan (n : ℕ) := (Fin n → Bool) × (Fin n → ℝ)
abbrev Input := Bool × (ℕ → ℝ)
def prior {n : ℕ} {α : Type} (f : Fin n → α) (h : ℕ → α) (t : Fin n) (k : ℕ) : α :=
  if k ≤ t.val then f ⟨t.val - k, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  else h (k - t.val - 1)
def model (n : ℕ) : ModelJudge.Model Input (Plan n) ℝ where
  Raw := fun _ => Plan n
  accepts := fun _ => True
  feasible := fun d x => ∀ t,
    (if prior x.1 (fun _ => d.1) t 1 then (1 : ℝ) else 0) ≤ x.2 t ∧
    prior x.2 (fun _ => d.2 0) t 1 ≤ x.2 t ∧
    (∀ k : Fin n, prior x.2 d.2 t k.val ≤ 2)
  observe := fun _ x => x
  value := fun _ x => ∑ i, x.2 i
  sense := .min
end WholeReference
def gold (n : ℕ) := WholeReference.model n
"""

_SUB = """
def submitted (n : ℕ) : ModelJudge.Model WholeReference.Input (WholeReference.Plan n) ℝ where
  Raw := fun _ => WholeReference.Plan n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ t k : Fin n, (if Fin.val k ≤ Fin.val t then
      (∑ i : Fin n, if Fin.val i + Fin.val k = Fin.val t then x.2 i else 0)
      else d.2 (Fin.val k - Nat.succ (Fin.val t))) ≤ 2) ∧
    (∀ t : Fin n, (if Fin.val t = 0 then d.2 0
      else ∑ i : Fin n, if Nat.succ (Fin.val i) = Fin.val t then x.2 i else 0) ≤ x.2 t) ∧
    (∀ t : Fin n, (if Fin.val t = 0 then (if d.1 then (1 : ℝ) else 0)
      else ∑ i : Fin n, if Nat.succ (Fin.val i) = Fin.val t ∧ x.1 i = true
        then (1 : ℝ) else 0) ≤ x.2 t)
  observe := fun _ x => x
  value := fun _ x => ∑ i, x.2 i
  sense := .min
"""


class SolverTransportTest(unittest.TestCase):
    def test_index_guard(self):
        compiled = {"feasible": _SUB + "\n#exit"}
        self.assertTrue(solver_transport.applicable(_REF, compiled))
        self.assertNotIn("#exit", solver_transport.source(_REF, compiled))
        self.assertFalse(solver_transport.applicable(_REF, {}))
        self.assertFalse(solver_transport.applicable(_REF, {"feasible": "∀ i, x i ≤ 1"}))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_transfers(self):
        modules = (*solver_transport.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        cases = (
            ("history and initial values", _SUB, "equivalent"),
            ("wrong history index", _SUB.replace("Nat.succ (Fin.val t)", "Fin.val t"), "unknown"),
            ("wrong initial value", _SUB.replace("d.2 0", "d.2 1"), "unknown"),
            ("wrong indicator", _SUB.replace("x.1 i = true", "x.1 i = false"), "unknown"),
            ("wrong objective", _SUB.replace("∑ i, x.2 i", "∑ i, x.2 i + 1"), "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, sub, status in cases:
                with self.subTest(name=name):
                    body = solver_transport.source(_REF, {"feasible": sub})
                    result = kernel._proof_result(compiler, core, header + _REF + sub + body)
                    self.assertEqual(result, (status, None, None))


if __name__ == "__main__":
    unittest.main()
