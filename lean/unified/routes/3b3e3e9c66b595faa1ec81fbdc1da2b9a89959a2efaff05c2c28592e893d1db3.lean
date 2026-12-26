import Upgrade

set_option autoImplicit false
theorem checkedClaim : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := different19
#print axioms checkedClaim
#check checkedClaim
