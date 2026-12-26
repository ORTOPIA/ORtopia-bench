import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
theorem invert (d : GInput p) : signed (signed d) = d := by
  simp [signed]
theorem result (p : GParam) :
    PlanGraph.Equivalent (model p) (adapted p) ∧
    ∀ d : GInput p, (model p).accepts d →
      signed (signed d) = d ∧ (∀ s, (signed d).logLoss s / d.serviceStandard s < 0) ∧
      ∀ x v, PlanGraph.Reachable (model p) d x v ↔
        PlanGraph.Reachable (submitted p) (signed d) x v := by
  refine ⟨fullClaim p,?_⟩
  intro d hd
  refine ⟨invert d,?_,(fullClaim p).2 d hd⟩
  intro s
  change -d.logLoss s / d.serviceStandard s < 0
  rw [neg_div]
  exact neg_neg_of_pos (sign d hd s)
end R15
end
#check R15.result
#print axioms R15.result
