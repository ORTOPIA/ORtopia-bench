import Repair
set_option autoImplicit false
noncomputable section
namespace Exact489
open PlanGraph Water WholeReference WaterGap
open scoped ENNReal

def literal : ModelJudge.Model Data Policy ℝ≥0∞ where
  Raw := fun _ => Policy
  accepts := valid
  feasible := original
  observe := fun _ z => z
  value := originalCost
  sense := .min

theorem separated :
    (gold ()).accepts d ∧ (gold ()).feasible d x ∧ ¬ literal.feasible d x := by
  refine ⟨accepted,feasible,?_⟩
  intro h
  have bad := (h.2 (fun _ => 2) (fun _ => by norm_num) 1).2.2.1
  norm_num [act,water,x,d] at bad

theorem result : ¬ Equivalent (gold ()) literal := by
  intro eq
  have ref : Reachable (gold ()) d x ((gold ()).value d x) :=
    ⟨x,feasible,rfl,rfl⟩
  obtain ⟨y,hy,e,_⟩ := (eq.2 d accepted _ _).mp ref
  change y = x at e
  exact separated.2.2 (e ▸ (show literal.feasible d y from hy))
end Exact489
end
#print axioms Exact489.separated
#check Exact489.separated
#print axioms Exact489.result
#check Exact489.result
