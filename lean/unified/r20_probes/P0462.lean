import Search
import PlanGraph
namespace R20Probe
open AllocationWitness
theorem checked :
    (WholeReference.model 2).accepts d ∧
    (WholeReference.model 2).sense = .min ∧ (submitted 2).sense = .min ∧
    IsLeast {v | ∃ x, (WholeReference.model 2).feasible d x ∧
      (WholeReference.model 2).value d x = v} (1:ℝ) ∧
    IsLeast {v | ∃ x, (submitted 2).feasible d x ∧ (submitted 2).value d x = v} (2:ℝ) ∧
    (1:ℝ) < 2 :=
  ⟨optimalGap.1,rfl,rfl,optimalGap.2.2.1,optimalGap.2.2.2,by norm_num⟩
#print axioms checked
end R20Probe
