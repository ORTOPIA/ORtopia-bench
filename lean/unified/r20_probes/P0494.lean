import Search
import PlanGraph
namespace R20Probe
open Search494
theorem checked :
    (WholeReference.model p).accepts d ∧
    (∃ x, (WholeReference.model p).feasible d x) ∧
    ¬ (∃ x, (submitted p).feasible d x) :=
  ⟨businessFailure.1,⟨x,referenceServes⟩,businessFailure.2.2.2⟩
#print axioms checked
end R20Probe
