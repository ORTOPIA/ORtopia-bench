import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
theorem different : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := fun h => serviceFirst (h _)
open Coincidence
theorem separation : (gold par).accepts d ∧
    (∃ x, (submitted par).feasible d x ∧ (submitted par).value d x = 23/4) ∧
    (∃ x, (gold par).feasible d x ∧ (gold par).value d x = 27/4) ∧
    (∀ x, (gold par).feasible d x → 27/4 ≤ (gold par).value d x) :=
  ⟨valid,⟨witness,feasible,better⟩,⟨_,optimum⟩,lowerBound⟩
#print axioms R14.separation
#check R14.separation
end R14
end
#print axioms R14.different
#check R14.different

