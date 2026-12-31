"""Check Trip graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_trips as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "List.foldl", "value": "List.foldl"}
_SUB = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  sense := .min
  observe := fun _ x => x
  feasible := fun d x =>
    let close := fun u : U p => if u.val.succ = p.slots then d.horizon
      else (u.val.succ : ℝ) * d.slotLength
    (∀ r ∈ x, r.visits.length ≥ 1 ∧ (r.visits.map (fun v => v.1)).Nodup) ∧
    (∀ r ∈ x, r.depart ≥ 0) ∧
    (∀ r ∈ x,
       let s := r.visits.foldl (fun (s : N p × ℝ × Prop) v =>
          (some v.1,v.2 + d.service v.1,s.2.2 ∧ v.2 ≥ s.2.1 + d.driveTime s.1 (some v.1) ∧
           d.earliest v.1 ≤ v.2 ∧ v.2 ≤ d.latest v.1)) (none,r.depart,True)
       s.2.2 ∧ r.returned = s.2.1 + d.driveTime s.1 none) ∧
    (∀ r ∈ x,
       let q := r.visits.foldl (fun s v => s + d.demand v.1) (0 : ℝ)
       let a := (r.firstSlot.val : ℝ) * d.slotLength
       q ≤ d.vehicleCap ∧ r.firstSlot.val ≤ r.lastSlot.val ∧
         r.returned ≤ a ∧ close r.lastSlot - a ≥ d.unloadTime * q ∧ close r.lastSlot ≤ d.horizon) ∧
    (∀ i : I p, (∑ r ∈ x, if i ∈ (r.visits.map (fun v => v.1)).toFinset then 1 else 0 : Nat) = 1) ∧
    (∀ t : ℝ, 0 ≤ t ∧ t ≤ d.horizon →
      (∑ r ∈ x, if r.depart ≤ t ∧ t < close r.lastSlot then 1 else 0 : Nat) ≤ d.fleet) ∧
    (∀ u : U p, (∑ r ∈ x, if r.firstSlot.val ≤ u.val ∧ u.val ≤ r.lastSlot.val then 1 else 0 : Nat)
      ≤ d.unloadingPositions)
  value := fun d x => ∑ r ∈ x,
    let s := r.visits.foldl (fun (s : N p × ℝ) v =>
      (some v.1,s.2 + d.distance s.1 (some v.1))) (none,0)
    s.2 + d.distance s.1 none
"""


class TripTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery"
                  / "Multitrip-Collection-With-Depot-Unloading-Queues_TRE_2021")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0094", LEAN, folder, core)
            for label, sub, expected in (
                    ("trip chain", _SUB, "equivalent"),
                    ("closed end", _SUB.replace("t < close", "t ≤ close"), "unknown"),
                    ("removed return", _SUB.replace("s.2 + d.distance s.1 none", "s.2"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
