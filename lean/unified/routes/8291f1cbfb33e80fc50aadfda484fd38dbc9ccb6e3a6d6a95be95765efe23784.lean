import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open Journey
def reference (p : GParam) := original p
theorem result (p : GParam) :
    Equivalent (reference p) (submitted p) ∧
    ¬(∃ x, (reference R14.p).feasible R14.d x) := by
  refine ⟨effective p,?_⟩
  rintro ⟨x,h⟩
  obtain ⟨y,hf,_,_⟩ := ((effective R14.p).2 R14.d
    (Journey.public R14.d R14.admission) _ _).mp ⟨x,h,rfl,rfl⟩
  exact R14.separation.2.2 ⟨y,hf⟩
end R15
end
#check R15.result
#print axioms R15.result
