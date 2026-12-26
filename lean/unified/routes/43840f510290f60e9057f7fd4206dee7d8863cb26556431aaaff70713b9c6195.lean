import Proof
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
noncomputable section
namespace StrictCheck
theorem Counter : ¬ (∀ p : GParam,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro all
  obtain ⟨ad,_,_,_,_,bound,⟨y,hy,hv⟩,_⟩ := unavailableGap
  obtain ⟨x,hx,_,he⟩ := ((all _).2 _ ad _ _).mpr ⟨y,hy,rfl,hv⟩
  have h := bound x hx
  unfold gold at h
  rw [he] at h
  exact not_lt_of_ge h zero_lt_one

end StrictCheck
end
#print axioms StrictCheck.Counter
#check StrictCheck.Counter
