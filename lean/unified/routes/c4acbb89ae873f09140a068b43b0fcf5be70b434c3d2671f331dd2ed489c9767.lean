import Repair
set_option autoImplicit false
namespace Audit449
open FleetContinuationScopes
-- Infinite-cost modes allowed in clauses costs, extended and physical.
-- R15 compares the two models on the input domain of WholeReference.model.
theorem excluded_modes (p : Parameter) (l : L p) :
    (∀ d : WholeReference.Stage p, d.data.allowed l = false →
      ¬ (WholeReference.model p).accepts (.inl d)) ∧
    (∀ d : WholeReference.Horizon p, d.allowed l = false →
      ¬ (WholeReference.model p).accepts (.inr d)) := by
  constructor
  · intro d h ha
    have wrong := ha.2 l
    rw [h] at wrong
    contradiction
  · intro d h ha
    have wrong := ha.2 l
    rw [h] at wrong
    contradiction
#print axioms Audit449.excluded_modes
#check Audit449.excluded_modes
end Audit449
