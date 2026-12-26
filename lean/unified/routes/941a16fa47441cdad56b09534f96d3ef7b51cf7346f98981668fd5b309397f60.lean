import Proof
set_option autoImplicit false
open WholeReference MeasureTheory
namespace R17
-- Compare the finite-profit filter with extended_integral. Conditional
-- only. Does not exhibit a particular admissible nonintegrable contract.
theorem result (d : Data) (x : Menu)
    (h : ¬ Integrable (earningsDensity d x)) :
    ¬ (model ()).feasible d x := fun e => h e.2
#check R17.result
#print axioms R17.result
end R17
