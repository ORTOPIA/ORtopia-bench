import Proof
open scoped BigOperators
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 7000
namespace Original35
-- Keep all customer data intact, including the actual unordered set of segments.
def exampleRows {p : GParam} (d : GInput p) : Prop :=
  d.chargeEfficiency = 85/100 ∧ d.dischargeEfficiency = 85/100 ∧
  ∀ q r : ℝ, (∃ i, d.slope i = q ∧ d.intercept i = r) ↔
      (q=0 ∧ r=0) ∨ (q=6/10 ∧ r= -42/100*d.high) ∨ (q= -6/10 ∧ r=42/100*d.high)
-- Prove the comparison on every set of coefficients, without assuming an
-- integer duration before the right endpoint is truncated.
theorem allRows (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun _ => True} (submitted p) := by
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d _ x hx
      refine ⟨x, ?_, rfl, rfl⟩
      simp only [gold, WholeReference.model, submitted] at hx ⊢
      ortopia_open hx [nonnegative, prefixNet, terminalNet, segmentSum, endSum]
      simp only [Finset.mul_sum, mul_ite, mul_zero, le_min_iff, PeriodWindow.last, true_and, Nat.cast_le] at hx ⊢
      simp only [ge_iff_le, gt_iff_lt, one_mul, neg_one_mul, neg_mul, le_min_iff,
        PeriodWindow.last, Nat.cast_le, Fin.le_def, true_and, sub_eq_add_neg,
        PeriodWindow.splitCost, PeriodWindow.splitNeg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.mul_sum, mul_ite, mul_zero] at hx ⊢
      ortopia_from hx

theorem result (p : GParam) :
    PlanGraph.Equivalent {gold p with accepts := exampleRows}
      {submitted p with accepts := exampleRows} := by
  exact ⟨rfl,fun d _ => (allRows p).2 d trivial⟩
end Original35
#check Original35.result
#print axioms Original35.result
#print axioms Original35.allRows
