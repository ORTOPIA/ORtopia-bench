import Repair
set_option autoImplicit false
namespace Business0496
open Interior WholeReference PlanGraph
-- No endpoint prior is used. The unmatched strategy is symmetric and pooling.
theorem interiorFailure (a : Prior) :
    ∃ y : Strategies, (model Baseline.par).feasible a.val y ∧ R15.symmetricPool a y ∧
       ¬ Reachable (submitted Baseline.par) a.val y ((model Baseline.par).value a.val y) := by
  obtain ⟨y,h,pooled,_,sep⟩ := R15.allPlans a
  refine ⟨y,h,pooled,?_⟩
  rintro ⟨x,hx,e,_⟩
  change x = y at e
  subst x
  exact sep y hx rfl

theorem noAllPairs :
    ¬ PlanGraph.Strict.AllFeasible (model Baseline.par) (submitted Baseline.par) := by
  let a : Prior := ⟨1/2,by norm_num⟩
  obtain ⟨y,h,_,absent⟩ := interiorFailure a
  exact fun c => absent (((Strict.allFeasible_iff.mp c).2 a.val
    ⟨a.property.1.le,a.property.2.le⟩ y _).mp ⟨y,h,rfl,rfl⟩)
end Business0496
#print axioms Business0496.interiorFailure
#print axioms Business0496.noAllPairs

