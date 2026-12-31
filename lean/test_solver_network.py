"""Regression tests for missing guards and truncated network balances."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_network


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_GUARD = """
namespace WholeReference
structure Parameter where
  units : Nat
inductive Category where
  | fixed | optional
  deriving DecidableEq
structure Input (p : Parameter) where
  group : Fin p.units → Category
  limit : Nat
structure Plan (p : Parameter) where
  count : Fin p.units → Nat
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => ∀ i,
    if d.group i = .optional then x.count i ≤ d.limit else x.count i = 0
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_UNGUARDED = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun d x => ∀ i, d.group i = .optional → x.count i ≤ d.limit
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""

_BALANCE = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  sites : Nat
  extra : Nat
abbrev Sample (p : Parameter) := Fin (p.extra+1)
structure Input (p : Parameter) where
  weight : Sample p → ℝ
structure Block (p : Parameter) where
  booked : Fin p.sites → Nat
  free : Fin p.sites → Nat
  seats : Fin p.sites → Fin p.sites → Nat
structure Plan (p : Parameter) where
  bound : Fin p.sites → Nat
  usage : Sample p → Block p
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => (∑ s, d.weight s) = 1
  feasible := fun _ x => ∀ s,
    let b := x.usage s
    ∀ i, b.booked i ≤ x.bound i ∧ b.free i + b.booked i = ∑ j, b.seats j i
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_SUBTRACT = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun _ x => ∀ s,
    let b := x.usage s
    ∀ i, b.booked i ≤ x.bound i ∧ b.free i = (∑ j, b.seats j i) - b.booked i
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class SolverNetworkTest(unittest.TestCase):
    def test_count_profile(self):
        for name, ref, sub in (("inactive-count", _GUARD, _UNGUARDED),
                               ("natural-balance", _BALANCE, _SUBTRACT)):
            compiled = {"observe": "x", "feasible": sub + "\n#exit"}
            self.assertEqual(solver_network.profile(ref, compiled), name)
            self.assertNotIn("#exit", solver_network.trial(ref, compiled))
            self.assertFalse(solver_network.applicable(ref, dict(compiled, observe="x.1")))
            with self.assertRaises(ValueError):
                solver_network.trial(ref, compiled, -1)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_counts(self):
        modules = (*solver_network.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        fixed = _UNGUARDED.replace("d.group i = .optional → x.count i ≤ d.limit",
                                   "if d.group i = .optional then x.count i ≤ d.limit else x.count i = 0")
        bounded = _SUBTRACT.replace("b.free i =", "b.booked i ≤ (∑ j, b.seats j i) ∧ b.free i =")
        cases = (
            ("inactive", _GUARD, _UNGUARDED, "different"),
            ("cleared count", _GUARD, fixed, "unknown"),
            ("truncated difference", _BALANCE, _SUBTRACT, "different"),
            ("difference with lower bound", _BALANCE, bounded, "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, status in cases:
                with self.subTest(name=name):
                    proof = solver_network.trial(ref, {"observe": "x", "feasible": sub})
                    result = kernel._proof_result(compiler, core, header + ref + sub + proof + "end\n", 1)
                    index = 0 if status == "different" else None
                    self.assertEqual(result, (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
