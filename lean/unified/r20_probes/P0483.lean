import Search
import PlanGraph
namespace R20Probe
open Search483
theorem checked :
    (WholeReference.model p).accepts d ∧
    (WholeReference.model p).sense = .min ∧ (submitted p).sense = .min ∧
    (∃ y, (WholeReference.model p).feasible d y ∧ (WholeReference.model p).value d y = 6) ∧
    (∀ z, (submitted p).feasible d z → 9 ≤ (submitted p).value d z) ∧ (6:ℝ) < 9 :=
  ⟨businessFailure.1,rfl,rfl,businessFailure.2.2.1,businessFailure.2.2.2,by norm_num⟩
#print axioms checked
end R20Probe
