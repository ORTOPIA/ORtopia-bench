import Bridge
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open WholeReference
theorem result (p : GParam) :
    Equivalent (asFeasibility p) (submitted p) ∧
    Equivalent (gold p) (asProfit p) ∧
    ∀ d x, (asProfit p).value d x = profit d ((submitted p).observe d x) :=
  ⟨reverse p,effective p,fun _ _ => rfl⟩
end R15
end
#check R15.result
#print axioms R15.result
