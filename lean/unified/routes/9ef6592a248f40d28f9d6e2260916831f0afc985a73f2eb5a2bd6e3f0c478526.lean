import Repair
set_option autoImplicit false
namespace Audit464
open Emergency
-- The old input had no submitted solution. The repaired reference drops
-- this input before comparing feasible sets.
theorem input_removed : (gold q).accepts d ∧
    (∀ y : GPlan q, ¬ (submitted q).feasible d y) ∧
    ¬ (R15.roadInterface q).accepts d :=
  ⟨accepted,impossible,(R15.result q).2.1⟩
#print axioms Audit464.input_removed
#check Audit464.input_removed
end Audit464
