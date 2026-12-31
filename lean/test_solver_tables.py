"""Regression tests for unused entries in observable decisions."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_tables


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_LOOP = """
namespace WholeReference
structure Parameter where
  periods : Nat
  points : Nat
abbrev Point (p : Parameter) := Fin (p.points + 2)
structure Input (p : Parameter) where
  count : Nat
structure Plan (p : Parameter) where
  edge : Fin p.periods → Point p → Point p → Bool
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.count
  feasible := fun _ x =>
    (∀ t i, x.edge t i i = false) ∧ (∀ t i j, i ≠ j → x.edge t i j = false)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_OFF_DIAGONAL = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun _ x => ∀ t i j, i ≠ j → x.edge t i j = false
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""

_MASK = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  sites : Nat
  layers : Nat
  cols : Fin (layers+1) → Nat
abbrev Index (p : Parameter) := Fin (p.cols 0)
structure Input (p : Parameter) where
  enabled : Fin p.sites → Fin p.sites → Bool
  small : Index p
  large : Index p
  upper : Index p → ℝ
structure Plan (p : Parameter) where
  weight : Index p → ℝ
  cells : Fin p.sites → Fin p.sites → Index p → ℝ
  table : (l : Fin (p.layers+1)) → Fin (p.cols l) → ℝ
private def bounded {p : Parameter} (d : Input p) (f : Index p → ℝ) := ∀ k, f k ≤ d.upper k
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => d.small ≠ d.large
  feasible := fun d x =>
    (∀ i j k, d.enabled i j = false → x.cells i j k = 0) ∧
    (∀ i j, 0 ≤ ∑ k, if d.enabled i j then x.cells i j k else 0) ∧
    x.weight d.small = 3 ∧ x.weight d.large = 7 ∧
    bounded d x.weight ∧ (∀ k, x.table 0 k = x.weight k)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_FILTERED = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i j, 0 ≤ ∑ k, if d.enabled i j then x.cells i j k else 0) ∧
    x.weight d.small = 3 ∧ x.weight d.large = 7 ∧
    (∀ k, x.weight k ≤ d.upper k) ∧ (∀ k, x.table 0 k = x.weight k)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class SolverTablesTest(unittest.TestCase):
    def test_select_on_public_fields(self):
        for name, ref, sub in (("self-loop", _LOOP, _OFF_DIAGONAL), ("disabled-edge", _MASK, _FILTERED)):
            compiled = {"observe": "x", "feasible": sub + "\n#exit"}
            self.assertEqual(solver_tables.profile(ref, compiled), name)
            self.assertNotIn("#exit", solver_tables.trial(ref, compiled))
            self.assertFalse(solver_tables.applicable(ref, dict(compiled, observe="x.1")))
            with self.assertRaises(ValueError):
                solver_tables.trial(ref, compiled, -1)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_table_entries(self):
        modules = (*solver_tables.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        no_loop = _OFF_DIAGONAL.replace("∀ t i j,", "(∀ t i, x.edge t i i = false) ∧ ∀ t i j,")
        zero = _FILTERED.replace("(∀ i j,", "(∀ i j k, d.enabled i j = false → x.cells i j k = 0) ∧ (∀ i j,")
        invalid = _LOOP.replace("0 < d.count", "2 < d.count")
        cases = (
            ("free loop", _LOOP, _OFF_DIAGONAL, ("different", (1, 1, 0), None)),
            ("forbid loops", _LOOP, no_loop, ("unknown", (1, 1, None), None)),
            ("outside domain", invalid, _OFF_DIAGONAL, ("unknown", (1, 0, None), None)),
            ("masked entry", _MASK, _FILTERED, ("different", (1, 1, 0), None)),
            ("fixed entry", _MASK, zero, ("unknown", (1, 1, None), None)),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, expected in cases:
                with self.subTest(name=name):
                    proof = solver_tables.trial(ref, {"observe": "x", "feasible": sub})
                    result = kernel._proof_result(compiler, core, header + ref + sub + proof + "end\n", 1)
                    self.assertEqual(result, expected)


if __name__ == "__main__":
    unittest.main()
