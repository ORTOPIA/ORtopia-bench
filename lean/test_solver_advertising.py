"""Check Advertising graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_advertising as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": ".targetS .targetG .knots .slots .people Real.rpow ∏ sInf",
         "value": ".revenueRisk sInf"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × (ℝ × (Spot p → ℝ) × (Viewer p → Spot p → ℝ)) ×
    ((Guarantee p → ℝ) × (Viewer p → Guarantee p → ℝ)) ×
    ((Guarantee p → ℝ) × (Viewer p → Guarantee p → ℝ))
  accepts := fun _ => True
  feasible := fun d x =>
    let riskCoef := fun (n : Nat) (risk : ℝ) =>
      if risk < 1/(2:ℝ)^n then (n:ℝ) else
        sInf {g : ℝ | g ≥ 1 ∧ g ≤ n ∧
          (∑ j : Fin (n+1), (∏ i : Fin j.val, ((n-i.val:Nat):ℝ)/((i.val+1:Nat):ℝ)) *
           max 0 (min 1 ((j.val:ℝ)+1-((n:ℝ)+g)/2))) / (2:ℝ)^n ≤ risk}
    let g := x.1.guaranteed
    let s := x.1.spot
    let h := x.2.1.2.1
    let m := x.2.1.2.2
    let hd := x.2.2.1.1
    let md := x.2.2.1.2
    let hr := x.2.2.2.1
    let mr := x.2.2.2.2
    (∀ j v, if v ∈ d.targetG j then g v j ≥ 0 ∧ g v j ≤ 1 else g v j = 0) ∧
    (∀ w v, if v ∈ d.targetS w then s v w ≥ 0 ∧ s v w ≤ 1 else s v w = 0) ∧
    (∀ w v, v ∈ d.targetS w → 0 ≤ m v w) ∧
    (∀ j, 0 ≤ hd j ∧ 0 ≤ hr j) ∧
    (∀ j v, v ∈ d.targetG j → 0 ≤ md v j) ∧
    (∀ v, (∑ j, if v ∈ d.targetG j then g v j else 0) +
      (∑ w, if v ∈ d.targetS w then s v w else 0) ≤ 1) ∧
    (∀ v, (∑ w, if v ∈ d.targetS w then m v w else 0) ≤ x.2.1.1) ∧
    (∀ w, h w-(∑ v ∈ d.targetS w,m v w) ≤ ∑ v ∈ d.targetS w,
      d.slots*d.rate v w*(d.mean v-d.width v)*s v w) ∧
    (∀ w v, v ∈ d.targetS w → m v w ≤ d.slots*d.rate v w*d.width v*s v w) ∧
    (∀ w, h w ≤ d.budget w) ∧
    (∀ j, let vs := d.targetG j
          (∑ v ∈ vs,d.slots*d.mean v*g v j) - (∑ v ∈ vs,md v j) -
            riskCoef vs.card (d.deliveryRisk j)*hd j ≥ d.demand j ∧
          (∑ v ∈ vs,mr v j) - riskCoef vs.card (d.reachRisk j)*hr j ≥ d.reach j) ∧
    (∀ j v, v ∈ d.targetG j → d.slots*d.width v*g v j ≤ hd j + md v j) ∧
    (∀ j v, v ∈ d.targetG j → ∀ k : Piece p,
      let l := d.knots v k.castSucc
      let u := d.knots v k.succ
      let mu := d.mean v
      let w := d.width v
      let pop := (d.people v:ℝ)
      let c := fun (b r : ℝ) => pop * (1 - Real.rpow (1-1/pop+Real.rpow (1-r) d.slots/pop) b)
      let grad := fun r => (c (mu+w) r-c (mu-w) r)/(2*w)
      let shift := fun r => (c (mu-w) r*(mu+w)-c (mu+w) r*(mu-w))/(2*w)
      let A := (grad u-grad l)/(u-l)
      let B := (u*grad l-l*grad u)/(u-l)
      let C := (shift u-shift l)/(u-l)
      let D := (u*shift l-l*shift u)/(u-l)
      let base := (mu*A+C)*g v j + mu*B + D
      mr v j - hr j ≤ base - (A*g v j+B)*w ∧ mr v j ≤ base)
  observe := fun _ x => x.1
  value := fun d x =>
    let riskCoef := fun (n : Nat) (risk : ℝ) =>
      if risk < 1/(2:ℝ)^n then (n:ℝ) else
        sInf {g : ℝ | g ≥ 1 ∧ g ≤ n ∧
          (∑ j : Fin (n+1), (∏ i : Fin j.val, ((n-i.val:Nat):ℝ)/((i.val+1:Nat):ℝ)) *
           max 0 (min 1 ((j.val:ℝ)+1-((n:ℝ)+g)/2))) / (2:ℝ)^n ≤ risk}
    (∑ w,x.2.1.2.1 w) - riskCoef p.segments d.revenueRisk*x.2.1.1
  sense := .max
"""


class AdvertisingTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/08_finance_business"
                  / "Guaranteed-And-Spot-Advertising-Allocation_OR(UTD-24)_2021")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0454", LEAN, folder, core)
            for label, sub, expected in (
                    ("expanded", _SUB, "equivalent"),
                    ("changed slope", _SUB.replace("(A*g v j+B)*w", "(A*g v j-B)*w"), "unknown"),
                    ("scaled risk", _SUB.replace("d.revenueRisk*x", "d.revenueRisk*2*x"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
