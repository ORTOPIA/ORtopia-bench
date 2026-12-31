"""Check PathPricing graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_path_pricing as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".assigned .chooseFreq .outsideChosen .rivalChosen "
         ".competitor .marginalCost .truck .path List.toFinset sSup"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    let u := fun b : Bool => if b then (1:Nat) else 0
    let v := fun b : Bool => if b then (1:ℝ) else 0
    let valid := fun b => 0 ≤ u b ∧ u b ≤ 1
    let w := fun a i => if d.truck a then (0:ℝ) else 720 / (2 * (d.freq a i:ℝ))
    let count := fun a => ∑ i, d.freq a i * u (x.chooseFreq a i)
    let cap := fun (y z : ℝ) b => 0 ≤ y ∧ y ≤ z ∧ y ≤ z * v b
    (∀ a i,valid (x.chooseFreq a i)) ∧
    (∀ k l,valid (x.selected k l)) ∧
    (∀ k,valid (x.outsideChosen k)) ∧ (∀ k,valid (x.rivalChosen k)) ∧
    (∀ a,(∑ i,u (x.chooseFreq a i)) = 1) ∧
    (∀ a i,u (x.chooseFreq a i) ≤ if i.val < p.frequencies a then 1 else 0) ∧
    (∀ a,1 ≤ count a) ∧
    (∀ k,(∑ l, x.volume k l) + x.outsideVolume k + x.rivalVolume k = d.demand k) ∧
    (∀ k l,cap (x.volume k l) (d.demand k) (x.selected k l)) ∧
    (∀ k,cap (x.outsideVolume k) (d.demand k) (x.outsideChosen k)) ∧
    (∀ k,cap (x.rivalVolume k) (d.demand k) (x.rivalChosen k)) ∧
    (∀ k,u (x.rivalChosen k) ≤ u (p.competitor k)) ∧
    (∀ k l,u (x.selected k l) ≤ if l.val < p.paths k then 1 else 0) ∧
    (∀ k l,0 ≤ x.price k l ∧ x.price k l ≤ d.outside k ∧
      x.price k l ≤ d.outside k*(if l.val < p.paths k then 1 else 0)) ∧
    (∀ k,0 ≤ x.marginalCost k ∧ x.marginalCost k ≤ d.outside k ∧
      (p.competitor k = true → x.marginalCost k ≤ d.rival k)) ∧
    (∀ k,x.outsideChosen k = true → x.marginalCost k = d.outside k) ∧
    (∀ k,x.rivalChosen k = true → x.marginalCost k = d.rival k) ∧
    (∀ a,(∑ k, ∑ l,(if a ∈ (d.path k l).toFinset then (1:ℝ) else 0)*x.volume k l) ≤
      d.perTrip a * (count a:ℝ)) ∧
    (∀ k l,
      let m := fun a => if a ∈ (d.path k l).toFinset then (1:ℝ) else 0
      let hi := ∑ a, m a * sSup {z : ℝ | ∃ i, z = w a i}
      let cur := ∑ a, m a * (∑ i, w a i * v (x.chooseFreq a i))
      let time := fun s => d.timeValue k * (d.travel k l + s) + d.reliabilityValue k * d.unreliable k l
      let gap := x.price k l + time cur - x.marginalCost k
      let off := 1-v (x.selected k l)
      0 ≤ gap ∧ gap ≤ (d.outside k + time hi)*off ∧
        d.travel k l + cur ≤ d.deadline k + (d.travel k l + hi)*off) ∧
    (∀ k l a i,
      let y := x.assigned k l a i
      0 ≤ y ∧ y ≤ d.demand k ∧ y ≤ x.volume k l ∧ y ≤ d.demand k * v (x.chooseFreq a i)) ∧
    (∀ k l a i,x.assigned k l a i ≤ d.demand k *
      ((if l.val < p.paths k then 1 else 0)*((if a ∈ (d.path k l).toFinset then 1 else 0)*
        ((1-v (d.truck a))*(if i.val < p.frequencies a then 1 else 0))))) ∧
    (∀ k (l : L k) a (i : F a),l.val < p.paths k ∧ a ∈ (d.path k l).toFinset ∧ ¬ d.truck a = true ∧
      i.val < p.frequencies a → x.volume k l - d.demand k * (1-v (x.chooseFreq a i)) ≤ x.assigned k l a i)
  observe := fun _ x => x
  value := fun d x =>
    let count := fun a => ∑ i, d.freq a i * (if x.chooseFreq a i then (1:Nat) else 0)
    let used := fun a => ∑ k, ∑ l,(if a ∈ (d.path k l).toFinset then (1:ℝ) else 0)*x.volume k l
    let w := fun a i => if d.truck a then (0:ℝ) else 720 / (2 * (d.freq a i:ℝ))
    (∑ k,(d.demand k*x.marginalCost k - d.outside k*x.outsideVolume k - d.rival k*x.rivalVolume k)) -
    (∑ k, ∑ l,(d.timeValue k*d.travel k l + d.reliabilityValue k*d.unreliable k l + d.variableCost k l) *
      x.volume k l) -
    (∑ k, ∑ l, ∑ a, ∑ i,(d.timeValue k+d.waitCost)*w a i*x.assigned k l a i) -
    (∑ a,d.fixedCost a*(count a:ℝ)) -
    d.idlePenalty * (∑ a,(d.perTrip a*(count a:ℝ) - used a))
  sense := .max
"""


class PathPricingTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery"
                  / "Competitive-Multimodal-Freight-Service-Pricing_TRE_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0028", LEAN, folder, core)
            for label, sub, expected in (
                    ("waiting and capacity", _SUB, "equivalent"),
                    ("changed deadline", _SUB.replace("d.deadline k", "d.deadline k + 1"), "unknown"),
                    ("idle surcharge", _SUB.replace("d.idlePenalty *", "(d.idlePenalty + 1) *"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
