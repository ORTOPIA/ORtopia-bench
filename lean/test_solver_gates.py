"""A public indicator channel cannot be renamed behind a fixed projection."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_gates


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_SELECTED = """
namespace Allocation
structure Parameter where
  orders : Nat
  sites : Nat
  choices : Nat
abbrev Node (p : Parameter) := Fin p.sites
abbrev Order (p : Parameter) := Fin p.orders
abbrev Choice (p : Parameter) := Fin p.choices
structure Input (p : Parameter) where
  src : Order p → Node p
  dst : Order p → Node p
  gain : Order p → ℝ
  cap : Order p → Option (Choice p) → Bool → ℝ
  size : Order p → ℝ
structure Plan (p : Parameter) where
  flow : Order p → ℝ
  switch : Order p → Option (Choice p) → Bool → Bool
private def bit (b : Bool) : ℝ := if b then 1 else 0
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (∀ a, d.src a ≠ d.dst a ∧ 0 ≤ d.size a) ∧
    (∀ i j : Node p, i ≠ j → ∃! a, d.src a = i ∧ d.dst a = j)
  feasible := fun d x => ∀ a, x.flow a = d.size a ∧
    ∀ h, -d.gain a ≤ d.cap a h false * bit (x.switch a h false) ∧
      x.flow a ≤ d.cap a h true * bit (x.switch a h true)
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end Allocation
"""
_REFERENCE = """
namespace WholeReference
abbrev Parameter := Allocation.Parameter
abbrev Plan := Allocation.Plan
abbrev Input := Allocation.Input
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  Allocation.model p
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_SUBMISSION = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun d x => ∀ a, x.flow a = d.size a ∧
    (∀ h : Option (Allocation.Choice p),
      -d.gain a ≤ (if x.switch a h true then d.cap a h true else 0) ∧
      x.flow a ≤ (if x.switch a h false then d.cap a h false else 0)) ∧
    (x.flow a ≤ (if x.switch a Option.none false then d.cap a Option.none false else 0))
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class SolverGatesTest(unittest.TestCase):
    def test_needs_public_paired_controls(self):
        compiled = {"observe": "x", "feasible": _SUBMISSION + "\n#exit"}
        ref = _REFERENCE + _SELECTED
        self.assertTrue(solver_gates.applicable(ref, compiled))
        self.assertEqual(solver_gates.profile(ref, compiled), "paired-gate")
        self.assertIn("namespace Trial3", solver_gates.trial(ref, compiled, index=3))
        self.assertNotIn("#exit", solver_gates.trial(ref, compiled))
        self.assertFalse(solver_gates.applicable(_REFERENCE, compiled))
        self.assertFalse(solver_gates.applicable(ref, dict(compiled, observe="x.1")))
        self.assertFalse(solver_gates.applicable(ref.replace("Bool → Bool", "Bool → Nat"), compiled))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_public_gate(self):
        modules = (*solver_gates.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {module}\n" for module in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        aligned = _SUBMISSION.replace(" true", " __temp").replace(" false", " true").replace(" __temp", " false")
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for sub, status, index in ((_SUBMISSION, "different", 0), (aligned, "unknown", None)):
                with self.subTest(status=status):
                    compiled = {"observe": "x", "feasible": sub}
                    body = solver_gates.trial(_REFERENCE + _SELECTED, compiled)
                    text = header + _SELECTED + _REFERENCE + sub + body + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, text, 1), (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
