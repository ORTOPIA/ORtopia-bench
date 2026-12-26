import Proof
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
noncomputable section
namespace StrictCheck
theorem Counter : ¬ (∀ p : GParam,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := fun h => ParcelService.unrestricted (h _)
end StrictCheck
end
#print axioms StrictCheck.Counter
#check StrictCheck.Counter
