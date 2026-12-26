import Mathlib.Data.Real.Sqrt
import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000
noncomputable section
open WholeReference
open scoped BigOperators
open Classical
attribute [local instance] Classical.propDecidable

namespace TrialP0165
/- Test projection of investment decisions before imposing any additional
   hypotheses on the scenario count. A disabled existing communication
   edge cannot be bought even if there are no recourse states. -/
abbrev par : GParam := ⟨1,0,2,1,0,0,0,1⟩
def d : GInput par where
  head := fun _ => 0
  tail := fun _ => 0
  wireHead := fun _ => 0
  wireTail := fun _ => 1
  dummy := 0
  controls := {1}
  genBus := fun _ => 0
  genControl := fun _ => 1
  switchControl := fun _ => 1
  newEdge := fun _ => false
  hardenable := fun _ => false
  oldSwitch := fun _ => false
  newSwitch := fun _ => false
  transformer := fun _ => false
  newGen := fun _ => false
  damaged := fun _ _ => false
  critical := fun _ => false
  cycle := fun _ => ∅
  busPhase := fun _ => {0}
  linePhase := fun _ => ∅
  genPhase := fun _ => ∅
  buildCost := fun _ => 7
  hardCost := fun _ => 1
  switchCost := fun _ => 1
  genCost := fun _ => 1
  cap := fun _ _ _ => 1
  demand := fun _ _ _ => 0
  criticalService := 1
  totalService := 1
  thermal := fun _ _ => 1
  lowShare := fun _ => 0
  highShare := fun _ => 1
  lowVolt := fun _ _ => 0
  highVolt := fun _ _ => 1
  resist := fun _ _ _ => 0
  react := fun _ _ _ => 0
  rootThree := Real.sqrt 3
  cosStep := 1
  sinStep := 0

def invest : GPlan par := ⟨fun _ => true,fun _ => false,fun _ => false,fun _ => false⟩
theorem admitted : (model par).accepts d := by
  refine ⟨⟨by decide,Or.inl ⟨rfl,rfl,rfl⟩⟩,Real.sqrt_nonneg _,Real.sq_sqrt (by norm_num : (0:ℝ)≤3),?_,?_⟩
  all_goals exact fun i => Fin.elim0 i

theorem offered : ∃ y, (submitted par).feasible d y ∧ (submitted par).observe d y = invest := by
  first
  | refine ⟨invest,?_,rfl⟩
  | refine ⟨(default,invest),?_,rfl⟩
  | refine ⟨⟨invest,by repeat' first | exact default | constructor | (intro i; exact Fin.elim0 i)⟩,?_,rfl⟩
  simp [submitted,par,WholeReference.Scenario,invest,d,Fin.forall_fin_succ]

theorem separate : ¬ PlanGraph.Equivalent (model par) (submitted par) := by
  obtain ⟨y,hy,eq⟩ := offered
  refine PlanGraph.candOnly d y admitted hy ?_
  rintro ⟨x,hx,h,_⟩
  rw [eq] at h
  have a := hx.1 (.inr 0) rfl
  change x.investment = invest at h
  rw [h] at a
  cases a
end TrialP0165
end
