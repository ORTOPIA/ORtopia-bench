"""Check SlotLift graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_slots as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": ".start .occupied .closed .stageLoad .roomEnd .complete "
         ".duration .overtime Prod.snd Fin.castSucc"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × ((i : I p) → (s : S) → R p s → Fin (p.slots+1) → Nat)
  accepts := fun _ => True
  feasible := fun d y =>
    let x := y.1
    let z := y.2
    let useAt := fun i s r (t : T p) =>
      ∑ a : Fin (p.slots+1), if a.val ≥ t.val.succ - d.duration i s ∧ a.val ≤ t.val.succ-1
        then z i s r a else 0
    let b := fun v : Bool => if v then (1 : Nat) else 0
    (∀ i s r a, z i s r a ≥ 0 ∧ z i s r a ≤ 1) ∧
    (∀ i s r (t : T p), z i s r t.castSucc = b (x.start i s r t)) ∧
    (∀ i s r t, b (x.occupied i s r t) ≥ 0 ∧ b (x.occupied i s r t) ≤ 1) ∧
    (∀ s r t, b (x.closed s r t) ≥ 0 ∧ b (x.closed s r t) ≤ 1) ∧
    (∀ s t, 0 ≤ x.stageLoad s t ∧ ∃ a : Nat, x.stageLoad s t = (a:ℝ)) ∧
    (∀ i s, 0 ≤ x.complete i s) ∧ (∀ s r, 0 ≤ x.roomEnd s r) ∧ (∀ s r, 0 ≤ x.overtime s r) ∧
    (∀ i s r (a : Fin (p.slots+1)), (a.val:Int) > (p.slots:Int) - d.duration i s → z i s r a = 0) ∧
    (∀ i s, (∑ r, ∑ a : Fin (p.slots+1),
      if (a.val:Int) ≤ (p.slots:Int) - d.duration i s then z i s r a else 0) = 1) ∧
    (∀ s r t, (∑ i, useAt i s r t) ≤ 1) ∧
    (∀ i s r t, useAt i s r t ≤ b (x.occupied i s r t)) ∧
    (∀ s t, x.stageLoad s t = ∑ i, ∑ r, if x.occupied i s r t then (1:ℝ) else 0) ∧
    (∀ s t, x.stageLoad s t ≤ ((if s.val = 0 then p.operatingRooms else p.recoveryRooms : Nat):ℝ)) ∧
    (∀ s, (∑ t, x.stageLoad s t) = ∑ i, (d.duration i s:ℝ)) ∧
    (∀ i s, x.complete i s = ∑ r, ∑ a : Fin (p.slots+1), ((a.val + d.duration i s : Nat):ℝ) * z i s r a) ∧
    (∀ i (s v : S), v.val.succ = s.val.succ+1 → x.complete i v - d.duration i v ≥ x.complete i s) ∧
    (∀ i (s v : S), v.val.succ = s.val.succ+1 → x.complete i v ≤ x.complete i s + d.duration i v) ∧
    (∀ s r (t : T p), (t.val.succ:ℝ) - x.roomEnd s r ≤
      (p.slots:ℝ) * (if x.closed s r t then (1:ℝ) else 0)) ∧
    (∀ s r t, (∑ i, b (x.occupied i s r t)) ≤ p.slots * (1 - b (x.closed s r t))) ∧
    (∀ s r, x.overtime s r ≥ x.roomEnd s r - d.normalEnd)
  observe := fun _ y => y.1
  value := fun d y => (∑ s, ∑ r, d.overtimeCost s * y.1.overtime s r) +
    ∑ s : S, ((if s.val = 0 then p.operatingRooms else p.recoveryRooms : Nat):ℝ) * d.capacityCost s
  sense := .min
"""


class SlotLiftTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/09_healthcare"
                  / "Surgery-And-Recovery-Room-Scheduling_MSOM(UTD-24)_2022")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0012", LEAN, folder, core)
            for label, sub, expected in (
                    ("padded schedule", _SUB, "equivalent"),
                    ("extra cost", _SUB.replace("* d.capacityCost s", "* (d.capacityCost s + 1)"), "unknown"),
                    ("extra overtime", _SUB.replace("- d.normalEnd", "- d.normalEnd + 1"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
