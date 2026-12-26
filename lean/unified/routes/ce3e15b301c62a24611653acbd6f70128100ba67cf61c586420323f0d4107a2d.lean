import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open Aid CompleteReliefEpigraph
def roadInterface (p : GParam) :=
  {gold p with accepts := fun d => supportOK d ∧ roadOK d}
theorem result (p : GParam) :
    Equivalent (roadInterface p) (original p) ∧
    ¬(roadInterface Emergency.q).accepts Emergency.d ∧
    (∀ d x, (submitted p).feasible d x → roadOK d) := by
  refine ⟨effective p,?_,fun _ _ h => h.2.1⟩
  intro h
  have bad := h.2 ⟨0,by decide⟩
  norm_num [Emergency.d,Emergency.z,Emergency.q,Fin.sum_univ_two] at bad
end R15
end
#check R15.result
#print axioms R15.result
