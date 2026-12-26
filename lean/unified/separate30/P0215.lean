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

namespace TrialP0215
/- R27's two grade bounds, two schedules and a nonzero capacity. To also
   expose a transposed loading/arrival axis, defer three of the first
   four tons. The other schedule delivers exactly (1,4) on both clocks.
   Both charges are checked under the current time-dependent quality cap. -/
abbrev par : GParam := ⟨1,1,1,1,2,fun _ => 2,fun _ _ => 1⟩
def d : GInput par where
  earliest := fun _ => 0
  latest := fun _ => 1
  qualityWeight := 1
  scheduleWeight := 1
  conversion := 1
  scheduleValue := fun _ j => if j.val = 0 then 2 else 1
  capacity := fun _ _ => 6
  upper := fun _ _ _ _ t => if t.val=0 then 4 else 2
  lower := fun _ _ _ _ _ => 1
  penalty := fun _ => 1
  production := fun _ j _ t => if j.val=t.val then 4 else 1
  composition := fun _ _ _ _ _ => 3
def plan (first : Bool) : GPlan par where
  select := fun _ j => if j.val=0 then first else !first
  route := fun _ _ _ _ j t u =>
    if j.val=0 then
      if first then (if t.val=u.val then 1 else if u.val=0 then 3 else 0) else 0
    else if first then 0 else if t.val=u.val then (if u.val=0 then 1 else 4) else 0

theorem admitted : (model par).accepts d := by
  simp [model,d,legal,par,Fin.forall_fin_succ,Fin.le_def,Fin.val_succ]

theorem offered (first : Bool) : (model par).feasible d (plan first) := by
  cases first <;>
    simp only [model,WholeReference.feasible,arrivals,bit,d,plan,par,
      Fin.sum_univ_one,Fin.sum_univ_two,Fin.forall_fin_succ,Fin.val_succ,Fin.le_def] <;>
    norm_num

theorem ranking :
    (model par).value d (plan true) = 0 ∧ (model par).value d (plan false) = 2 := by
  simp only [model,objective,penaltyCost,arrivals,bit,d,plan,par,Fin.sum_univ_one,
    Fin.sum_univ_two,Fin.val_succ,Fin.le_def]
  norm_num [max_def]

theorem separate : ¬ PlanGraph.Equivalent (model par) (submitted par) := by
  intro eq
  have necessary (b : Bool) : (submitted par).feasible d (plan b) ∧
      (submitted par).value d (plan b) = (model par).value d (plan b) := by
    obtain ⟨x,hx,h,v⟩ := (eq.2 d admitted _ _).mp ⟨plan b,offered b,rfl,rfl⟩
    change x = plan b at h
    subst x
    exact ⟨hx,v⟩
  have a := (necessary true).2
  have b := (necessary false).2
  rw [ranking.1] at a
  rw [ranking.2] at b
  simp only [submitted] at a b
  simp only [d,plan,par,Fin.sum_univ_one,Fin.sum_univ_two,Fin.val_succ,Fin.le_def] at a
  norm_num [max_def] at a
  all_goals simp only [d,plan,par,Fin.sum_univ_one,Fin.sum_univ_two,Fin.val_succ,Fin.le_def] at b
  all_goals norm_num [max_def] at b
end TrialP0215
end
