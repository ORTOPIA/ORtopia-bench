import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
theorem direct : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := wholeVerified
end R14
end
#print axioms R14.direct
#check R14.direct

