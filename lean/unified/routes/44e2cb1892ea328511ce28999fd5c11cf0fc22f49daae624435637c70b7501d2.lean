import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open WholeReference Contract MeasureTheory
def quoted (p : GParam) :=
  {submitted p with observe := fun _ x => clean x,
                    feasible := fun d x => (submitted p).feasible d x ∧ budgetDomain d x}
theorem result (p : GParam) :
    Equivalent (gold p) (quoted p) ∧
    ∀ (d : GInput p), (gold p).accepts d → ∀ x, (quoted p).feasible d x →
      (clean x).price =ᵐ[d.law] x.price ∧ (gold p).value d (clean x) = (submitted p).value d x := by
  refine ⟨effective p,?_⟩
  intro d hd x hx
  obtain ⟨a,b⟩ := enough d hd x hx.1 hx.2
  exact (finiteTransfer d hd x hx.1 a b).2
end R15
end
#check R15.result
#print axioms R15.result
