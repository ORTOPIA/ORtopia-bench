"""Distinguish hidden time predicates from observable matrix entries."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_instant, solver_triangular


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_CLOCK = """
namespace WholeReference
structure Parameter where
  Outcome : Type
  count : Nat
structure Input (p : Parameter) where
  readout : p.Outcome → Fin p.count → ℝ → ℝ
  cut : ℝ → ℝ
  surely : (p.Outcome → Prop) → Prop
  level : (p.Outcome → ℝ) → p.Outcome → Fin p.count → ℝ → ℝ
structure Plan (p : Parameter) where
  rate : p.Outcome → ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.count ∧ d.surely (fun _ => True)
  feasible := fun d x => d.surely (fun w => ∀ i, d.readout w i (d.cut 0) = d.level x.rate w i 0)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
"""

_TRIANGLE = """
namespace WholeReference
structure Parameter where
  steps : Nat
abbrev Step (p : Parameter) := Fin p.steps
structure Input (p : Parameter) where
  price : ℝ
structure Table (p : Parameter) where
  flow : Step p → Step p → ℝ
structure Plan (p : Parameter) where
  supply : Table p
private def valid {p : Parameter} (v : Table p) : Prop :=
  ∀ i j, 0 ≤ v.flow i j
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.price
  feasible := fun _ x => valid x.supply
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
"""

_SUB = """
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold := WholeReference.model
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := @row@
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""

_YES = ("different", (1, 1, 0), None)
_NO = ("unknown", (1, 1, None), None)
_BLOCKED = ("unknown", (1, 0, None), None)
_HINT = {"observe": "x", "feasible": "sSup test = 0\n#exit"}


class TemporalTest(unittest.TestCase):
    def test_scope(self):
        for strategy, ref in ((solver_instant, _CLOCK), (solver_triangular, _TRIANGLE)):
            self.assertTrue(strategy.applicable(ref, _HINT))
            self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="(Prod.fst x)")))
            trial = strategy.trial(ref, _HINT, 2)
            self.assertIn("namespace Trial2", trial)
            self.assertNotIn("#exit", trial)
            with self.assertRaises(ValueError):
                strategy.trial(ref, _HINT, "1\n#exit")

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_time_and_matrix_domains(self):
        modules = (*solver_instant.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        start = "fun d x => d.surely (fun w => ∀ i, d.level x.rate w i 0 = 0)"
        row = "fun _ x => ∀ i j : WholeReference.Step p, j.val ≤ i.val → 0 ≤ x.supply.flow i j"
        cases = (
            ("initial condition", solver_instant, _CLOCK, start, _YES),
            ("same level", solver_instant, _CLOCK, start.replace("= 0", "= d.readout w i (d.cut 0)"), _NO),
            ("clock fixed", solver_instant,
             _CLOCK.replace("0 < p.count ∧", "0 < p.count ∧ d.surely (fun w => ∀ i, d.readout w i 0 = 0) ∧"),
             start, _BLOCKED),
            ("masked region", solver_triangular, _TRIANGLE, row, _YES),
            ("full region", solver_triangular, _TRIANGLE, row.replace("j.val ≤ i.val → ", ""), _NO),
            ("domain condition", solver_triangular,
             _TRIANGLE.replace("0 ≤ d.price", "p.steps < 2 ∧ 0 ≤ d.price"), row, _BLOCKED),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, strategy, ref, sub, expected in cases:
                with self.subTest(name=name), proof_limits.proof_window():
                    src = header + ref + _SUB.replace("@row@", sub) + strategy.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), expected)


if __name__ == "__main__":
    unittest.main()
