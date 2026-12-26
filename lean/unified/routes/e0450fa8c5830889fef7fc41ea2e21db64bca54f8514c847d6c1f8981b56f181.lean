import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
theorem threshold : ∀ p : GParam, (WholeReference.model p).sense = .min ∧ (submitted p).sense = .min ∧
    ∀ d, (WholeReference.model p).accepts d → ∀ z : ℝ,
    ((∃ x, (WholeReference.model p).feasible d x ∧ (WholeReference.model p).value d x ≤ z) ↔
     ∃ y, (submitted p).feasible d y ∧ (submitted p).value d y ≤ z) :=
  fun p => ⟨rfl,rfl,fun d hd z => (effective (p:=p) d hd z).symm⟩
end R14
end
#print axioms R14.threshold
#check R14.threshold

