import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
theorem different : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := fun h => oldInterface (h _)
open ActualTrip
theorem separation : (gold par).accepts edge ∧
    (∃ x,(gold par).feasible edge x) ∧ ¬∃ y,(submitted par).feasible edge y :=
  ⟨trivial,⟨idle,base⟩,fun ⟨y,h⟩ => excluded y h⟩
theorem mandatoryGap : (gold par).accepts d ∧ (∃ x,(gold par).feasible d x) ∧
    ¬∃ y,(withMandatory par).feasible d y :=
  ⟨trivial,⟨failed,canFail⟩,fun ⟨x,h⟩ => noMandatoryReplay ⟨x,h.1.1,h.2⟩⟩
#print axioms R14.separation
#check R14.separation
#print axioms R14.mandatoryGap
#check R14.mandatoryGap
end R14
end
#print axioms R14.different
#check R14.different

