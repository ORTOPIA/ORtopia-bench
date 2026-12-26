import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
def reference (p : GParam) := {model p with
  accepts := fun d => (model p).accepts d ∧ ∀ i, 0 ≤ d.density i ∧ 0 ≤ d.emptyFactor i ∧ 0 ≤ d.emptyDensity i}
theorem result (p : GParam) : PlanGraph.Equivalent (reference p) (submitted p) := by
  refine ⟨rfl,?_⟩
  intro d hd x v
  have e := (fullClaim p).2 d hd.1 x v
  refine e.trans ?_
  constructor
  · rintro ⟨y,hy,ho,hv⟩
    exact ⟨y,hy.1,ho,hv⟩
  · rintro ⟨y,hy,ho,hv⟩
    exact ⟨y,⟨hy,Supply.physical d hd.1 hd.2 y hy⟩,ho,hv⟩
end R15
end
#check R15.result
#print axioms R15.result
