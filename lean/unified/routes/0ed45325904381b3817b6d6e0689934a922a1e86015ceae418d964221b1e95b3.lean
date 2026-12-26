import Upgrade

set_option autoImplicit false
theorem checkedClaim : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := R14.different
#print axioms checkedClaim
#check checkedClaim
