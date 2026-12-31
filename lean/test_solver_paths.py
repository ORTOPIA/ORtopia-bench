"""Guarded path coordinates and admissibility of observed policies."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_paths


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_GRAPH = """
namespace WholeReference
abbrev Parameter := Nat
abbrev Node (n : Parameter) := Fin (n+1)
def sink (n : Nat) : Node n := Fin.last n
structure Input (n : Parameter) where
  limit : ℝ
structure Plan (n : Parameter) where
  used : Node n → Node n → Bool
  delay : Node n → ℝ
def feasible {n : Nat} (d : Input n) (x : Plan n) :=
  x.delay (sink n) = 0 ∧ ∀ i, 0 ≤ x.delay i
def model (n : Parameter) : ModelJudge.Model (Input n) (Plan n) ℝ where
  Raw := fun _ => Plan n
  accepts := fun d => 0 < d.limit
  feasible := feasible
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (n : GParam) := WholeReference.model n
"""

_OPEN = """
def submitted (n : GParam) : ModelJudge.Model (GInput n) (WholeReference.Plan n) ℝ where
  Raw := fun _ => WholeReference.Plan n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ s : Finset (Fin n), Finset.card s ≠ 0 → 0 < d.limit) ∧ (∀ i, 0 ≤ x.delay i)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""

_POLICY = """
open MeasureTheory
open scoped ENNReal
namespace WholeReference
structure Parameter where
  horizon : Nat
  lead : Nat
abbrev State (p : Parameter) := ℝ × (Fin p.lead → ℝ)
structure Input (p : Parameter) where
  unitCost : ℝ
  rate : ℝ
  noise : Measure ℝ
  start : State p
structure Plan (p : Parameter) where
  action : Fin p.horizon → State p → Measure ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ≥0∞ where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (0 < p.lead ∧ p.lead < p.horizon ∧ 0 < d.unitCost ∧ 0 < d.rate ∧
     IsProbabilityMeasure d.noise ∧ (∀ᵐ z ∂d.noise, 0 ≤ z) ∧
     Integrable (fun z : ℝ => z^3) d.noise ∧ (∀ z : ℝ, d.noise {z} ≠ 1) ∧ True) ∧
    p.lead = 1 ∧ ∃ r : ℝ, 0 < r ∧ d.noise {0} = 1/2 ∧ d.noise {r} = 1/2
  feasible := fun _ x => ∀ t,
    (∀ A : Set ℝ, MeasurableSet A → Measurable (fun s => x.action t s A)) ∧
    ∀ s, IsProbabilityMeasure (x.action t s) ∧ (x.action t s) {z : ℝ | z < 0} = 0
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_GUARD = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ≥0∞ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun _ x =>
    (∀ t (s : WholeReference.State p), (0 ≤ s.1 ∧ ∀ i, 0 ≤ s.2 i) →
      IsProbabilityMeasure (x.action t s) ∧ (x.action t s) {z : ℝ | z < 0} = 0) ∧
    (∀ t (A : Set ℝ), MeasurableSet A →
      Measurable (fun s : {u : WholeReference.State p // 0 ≤ u.1 ∧ ∀ i, 0 ≤ u.2 i} =>
        x.action t (Subtype.val s) A))
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class SolverPathsTest(unittest.TestCase):
    def test_observation_and_profiles(self):
        for name, ref, sub in (("terminal-coordinate", _GRAPH, _OPEN), ("state-guard", _POLICY, _GUARD)):
            compiled = {"observe": "x", "feasible": sub + "\n#exit"}
            self.assertEqual(solver_paths.profile(ref, compiled), name)
            self.assertNotIn("#exit", solver_paths.trial(ref, compiled))
            self.assertFalse(solver_paths.applicable(ref, dict(compiled, observe="x.1")))
            with self.assertRaises(ValueError):
                solver_paths.trial(ref, compiled, -1)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_coordinates(self):
        modules = (*solver_paths.IMPORTS, "Mathlib.MeasureTheory.Integral.Bochner", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        fixed = _OPEN.replace("(∀ i,", "x.delay (WholeReference.sink n) = 0 ∧ (∀ i,")
        all_states = _GUARD.replace("(0 ≤ s.1 ∧ ∀ i, 0 ≤ s.2 i) →", "")
        cases = (
            ("free terminal", _GRAPH, _OPEN, "different"),
            ("fixed terminal", _GRAPH, fixed, "unknown"),
            ("nonnegative states only", _POLICY, _GUARD, "different"),
            ("probability at every state", _POLICY, all_states, "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, status in cases:
                with self.subTest(name=name):
                    proof = solver_paths.trial(ref, {"observe": "x", "feasible": sub})
                    result = kernel._proof_result(compiler, core, header + ref + sub + proof + "end\n", 1)
                    index = 0 if status == "different" else None
                    self.assertEqual(result, (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
