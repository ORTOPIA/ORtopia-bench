import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open BrownianQueue
theorem result (p : GParam) :
    Equivalent (Sections.paper p) (Sections.manuscript p) ∧
    Equivalent (gold p) (Limit.original p) ∧
    ∀ d, (gold p).accepts d → ∀ x, (gold p).feasible d x →
      (Sections.paper p).feasible d x := by
  refine ⟨Sections.equivalent p, effective p, ?_⟩
  intro d hd x hx
  exact Sections.fromJoint hd x hx
end R15
end
#check R15.result
#print axioms R15.result
