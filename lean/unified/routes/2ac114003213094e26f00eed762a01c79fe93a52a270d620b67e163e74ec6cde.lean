import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open ActualTrip
theorem result (p : GParam) :
    Equivalent (TripGraph.paper p) (TripGraph.original p) ∧
    (¬∃ x, (TripGraph.paper par).feasible d x) ∧
    (¬∃ y, (TripGraph.original par).feasible d y) := by
  refine ⟨effective p,?_,noMandatoryReplay⟩
  rintro ⟨x,h⟩
  exact noMandatoryReplay ⟨restore d x,(exactReplay d x).mpr h.1,(TripGraph.coverage h.1).mp h.2⟩
end R15
end
#check R15.result
#print axioms R15.result
