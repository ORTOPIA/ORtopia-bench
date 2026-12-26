import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
open EV
theorem result (p : GParam) : PlanGraph.Equivalent (road p) (submitted p) ∧
    ∀ d : GInput p, ∀ x : GPlan p,
      (PlanGraph.Reachable (submitted p) d x ((model p).value d x) ↔
        (model p).feasible d x ∧ noCycles x) ∧
      ((model p).accepts d → physical d → (model p).feasible d x → noCycles x) := by
  refine ⟨evenAtZero p,?_⟩
  intro d x
  constructor
  · constructor
    · rintro ⟨⟨z,o⟩,h,r,_⟩
      change z = x at r
      subst z
      obtain ⟨f,rank⟩ := (EV.eqv d x o).mpr h
      exact ⟨f,(characterize d x f).mp ⟨o,rank⟩⟩
    · rintro ⟨f,nc⟩
      obtain ⟨o,r⟩ := (characterize d x f).mpr nc
      exact ⟨(x,o),(EV.eqv d x o).mp ⟨f,r⟩,rfl,EV.cost d x o⟩
  · intro hd hp hx
    exact (characterize d x hx).mp (EV.order d x hd hp hx)
end R15
end
#check R15.result
#print axioms R15.result
