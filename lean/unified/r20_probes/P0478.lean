import Search
import PlanGraph
namespace R20Probe
open RailWitness
theorem checked :
    (WholeReference.model p).accepts d ∧
    (∃ x, (WholeReference.model p).feasible d x) ∧
    ¬ (∃ x, (submitted p).feasible d x) :=
  ⟨terminationOnly.1,⟨[],terminationOnly.2.2.1⟩,terminationOnly.2.2.2.2⟩
#print axioms checked
end R20Probe
