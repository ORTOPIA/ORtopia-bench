import InputContract
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => (GPlan p)
  accepts := fun _ => True
  feasible := fun d x =>
    0 ≤ x.reserve ∧ (∀ j, 0 ≤ x.margin j ∧ x.adjustment j ≤ 0) ∧
    (∀ r, (∑ a, d.resource r a * x.purchase a) ≤ d.capacity r) ∧
    (∀ j a, x.selectedPart j a + x.otherPart j a = x.purchase a) ∧
    (∀ j, let z : ℝ := if x.keep j then 1 else 0
          (∀ r, (∑ a, d.resource r a * x.selectedPart j a) ≤ z*d.capacity r ∧
                (∑ a, d.resource r a * x.otherPart j a) ≤ (1-z)*d.capacity r) ∧
          (∑ a, d.cost a*x.selectedPart j a) + d.lowerBound*(1-z) ≤ x.epigraph ∧
          (∑ a, d.cost a*x.otherPart j a) + d.lowerBound*z ≤ x.epigraph ∧
          x.adjustment j + x.reserve ≤ x.margin j) ∧
    d.radius*d.dualNorm (d.response 0 x.purchase)-d.risk*x.reserve ≤
      (∑ j, x.adjustment j) / ((p.otherSamples+1 : Nat) : ℝ) ∧
    (∀ i j,
       let a := if x.keep j then d.response i (x.selectedPart j) else d.responseAtZero i (x.selectedPart j)
       let b := if x.keep j then d.limit i (x.selectedPart j) else d.limitAtZero i (x.selectedPart j)
       (∑ c, a c * d.sample j c) + x.margin j ≤ b) ∧
    (∑ j, if x.keep j then (1 : ℝ) else 0) ≥ ((p.otherSamples+1 : Nat) : ℝ) -
      ((p.otherSamples+1 : Nat) : ℝ)*d.risk + (if 0 < d.radius then 1 else 0)
  observe := fun d x => x
  value := fun d x => (WholeReference.Plan.epigraph x)
  sense := ModelJudge.Sense.min
end
