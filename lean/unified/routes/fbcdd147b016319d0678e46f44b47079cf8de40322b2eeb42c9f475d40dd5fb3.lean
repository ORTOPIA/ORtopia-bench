import Predicates
import PlanGraph
open WholeReference ModelJudge
open scoped BigOperators
set_option autoImplicit false
noncomputable section

-- The connected components, endpoints, and parallel arcs are unrestricted.
-- No theorem below needs either the gold or the submitted input guard.
theorem interiorIff {p : Parameter} (d : Input p) (x : Plan p) :
    internalFlow p d x ↔ sub3 p d x := by
  have h : ∀ a b : Bool, ((a = false ∧ b = false) ↔ ¬(a = true ∨ b = true)) := by decide
  simp only [internalFlow, sub3, h]

theorem feasibleIff {p : Parameter} (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨s,t,i,m,e,a,b,z⟩
    exact ⟨z,s,t,(interiorIff d x).mp i,m,e,a,b⟩
  · rintro ⟨z,s,t,i,m,e,a,b⟩
    exact ⟨s,t,(interiorIff d x).mpr i,m,e,a,b,z⟩

theorem valueEq {p : Parameter} (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  change negativeCost p d x = sub8 p d x
  simp only [negativeCost, sub8, zero_sub, neg_mul, Finset.sum_neg_distrib]

theorem allInputs {p : Parameter} (d : Input p) (y : Plan p) (v : Value p) :
    PlanGraph.Reachable (model p) d y v ↔ PlanGraph.Reachable (submitted p) d y v := by
  constructor
  · rintro ⟨x,hx,hy,hv⟩
    exact ⟨x,(feasibleIff d x).mp hx,hy,(valueEq d x).symm.trans hv⟩
  · rintro ⟨x,hx,hy,hv⟩
    exact ⟨x,(feasibleIff d x).mpr hx,hy,(valueEq d x).trans hv⟩

theorem effective (p : Parameter) : PlanGraph.Equivalent (model p) (submitted p) :=
  ⟨rfl, fun d _ y v => allInputs d y v⟩

theorem unrestricted (p : Parameter) :
    PlanGraph.Equivalent { model p with accepts := fun _ => True } (submitted p) :=
  ⟨rfl, fun d _ y v => allInputs d y v⟩

end
#print axioms interiorIff
#print axioms feasibleIff
#print axioms valueEq
#print axioms allInputs
#print axioms effective
#print axioms unrestricted


example : ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
