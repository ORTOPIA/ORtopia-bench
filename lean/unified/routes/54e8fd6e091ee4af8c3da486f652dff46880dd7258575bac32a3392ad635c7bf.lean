import Repair
set_option autoImplicit false
namespace Audit495
open ActualTrip
-- The setting beta != 0 is an explicit input restriction in the manuscript.
-- This witness concerns input coverage. It is not an in-domain counterexample.
theorem beta_omitted :
    edge.beta = 0 ∧
    (TripGraph.original par).accepts edge ∧
    (TripGraph.original par).feasible edge (restore edge idle) ∧
    (∀ y, ¬ (submitted par).feasible edge y) := by
  refine ⟨rfl,True.intro,⟨(exactReplay edge idle).mpr base,?_⟩,excluded⟩
  intro a b r hr
  exact (List.not_mem_nil _ hr).elim
#print axioms Audit495.beta_omitted
#check Audit495.beta_omitted
end Audit495
