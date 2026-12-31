"""Audit rolling capacities and fractional strict-bound refutations."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_capacity, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_WINDOWS = """
open scoped BigOperators
namespace WholeReference
structure Input (n : ℕ) where
  base : Fin n → ℝ
  width : Fin n → ℕ
structure Plan (n : ℕ) where
  used : Fin n → Fin (n+1) → Bool
  amount : Fin n → Fin (n+1) → ℝ
  blocks : Fin n → Fin (n+1) → Fin n → ℝ
private def indicator (a : Bool) : ℝ := if a then 1 else 0
private def pieces {n : ℕ} (x : Plan n) (i : Fin n) (t : Fin (n+1)) := ∑ k, x.blocks i t k
def model (n : ℕ) : ModelJudge.Model (Input n) (Plan n) ℝ where
  Raw := fun _ => Plan n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i t, x.amount i t = d.base i * indicator (x.used i t) + pieces x i t) ∧
    (∀ i, x.used i 0 = false) ∧
    (∀ i (t : Fin (n+1)),
      (∑ j : Fin (n+1), if j.val ≤ t.val ∧ t.val < j.val + d.width i then indicator (x.used i j) else 0) ≤
        pieces x i ⟨t.val - d.width i, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
def gold (n : ℕ) := WholeReference.model n
"""

_EXPANDED = """
def submitted (n : ℕ) : ModelJudge.Model (WholeReference.Input n) (WholeReference.Plan n) ℝ where
  Raw := fun _ => WholeReference.Plan n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i (t : Fin (n+1)), t.val = 0 → x.used i t = false) ∧
    (∀ i (t u : Fin (n+1)), u.val = t.val - d.width i →
      (∑ j : Fin (n+1), if j.val ≥ t.val + 1 - d.width i ∧ j.val ≤ t.val
          then (if x.used i j then (1 : ℝ) else 0) else 0) ≤
      x.amount i u - d.base i * (if x.used i u then 1 else 0)) ∧
    (∀ i t, x.amount i t = d.base i * (if x.used i t then 1 else 0) + ∑ k, x.blocks i t k)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""

_FRACTION = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  extra : Nat
structure Input (p : Parameter) where
  fraction : ℝ
structure Plan (p : Parameter) where
  use : Fin (p.extra+1) → Bool
private def unused {p : Parameter} (x : Plan p) := ∑ j, if x.use j then (0 : ℝ) else 1
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.fraction ∧ d.fraction < 1
  feasible := fun d x => unused x ≤ (p.extra + 1 : ℝ) * d.fraction
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .max
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_STRICT = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∑ j, if x.use j then (0 : ℝ) else 1) < (p.extra + 1 : ℝ) * d.fraction + 1
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .max
"""


class SolverCapacityTest(unittest.TestCase):
    maxDiff = None

    def test_selection_only(self):
        compiled = {"feasible": _EXPANDED + "\n#exit"}
        self.assertTrue(solver_capacity.applicable(_WINDOWS, compiled))
        self.assertNotIn("#exit", solver_capacity.source(_WINDOWS, compiled))
        problem = {"feasible": _STRICT + "\n#exit", "observe": "x"}
        self.assertTrue(solver_capacity.witness_applicable(_FRACTION, problem))
        self.assertNotIn("#exit", solver_capacity.trial(_FRACTION, problem))
        self.assertFalse(solver_capacity.witness_applicable(_FRACTION, dict(problem, observe="x.1")))
        self.assertFalse(solver_capacity.witness_applicable("", problem))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_windows_and_counts(self):
        modules = (*solver_capacity.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, sub, expected in (
                ("clipped baseline", _EXPANDED, "equivalent"),
                ("longer window", _EXPANDED.replace("t.val + 1 -", "t.val -"), "unknown"),
                ("wrong sign", _EXPANDED.replace("u - d.base", "u + d.base"), "unknown"),
                ("wrong direction", _EXPANDED.replace(".min", ".max"), "unknown"),
            ):
                with self.subTest(name=name):
                    body = solver_capacity.source(_WINDOWS, {"feasible": sub})
                    result = kernel._proof_result(compiler, core, header + _WINDOWS + sub + body)
                    self.assertEqual(result, (expected, None, None))
            modules = (*solver_witness.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
            header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
            for name, sub, expected, index in (
                ("loose count", _STRICT, "different", 0),
                ("no separating point", _STRICT.replace("d.fraction + 1", "d.fraction"), "unknown", None),
            ):
                with self.subTest(name=name):
                    trial = solver_capacity.trial(_FRACTION, {"feasible": sub, "observe": "x"})
                    result = kernel._proof_result(compiler, core, header + _FRACTION + sub + trial + "end\n", 1)
                    self.assertEqual(result, (expected, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
