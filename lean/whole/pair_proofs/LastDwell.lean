import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace LastDwell
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}



-- One train, two endpoints, horizon of three minutes, one passenger
-- group assigned to the train. Every stop must dwell exactly one minute.
abbrev sample : Parameter := ⟨1,0,3,1,fun _ => 1,0⟩
def sampleD : Input sample :=
  ⟨fun _ => 1,fun _ _ => 0,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,
   fun _ => 1,fun _ => 0,fun _ => 0,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,
   fun _ _ => 0,fun _ _ => 0,1,fun u v _ => decide (u < v),fun _ _ _ => 1,
   1,fun _ => 0,fun _ => 1,fun _ _ => 1,fun _ _ _ => 1,1,1,1,1,1⟩
def sampleX : Plan sample :=
  ⟨⟨fun _ _ => true,fun _ u => if u.val = 0 then 0 else 2,
      fun _ u => if u.val = 0 then 1 else 2⟩,
   fun _ => ⟨fun _ _ => 0,fun _ _ _ => none,fun _ => .inl 0⟩⟩

theorem legalData : (model sample).accepts sampleD := by
  norm_num [model,sample,sampleD,Scenario,Fin.sum_univ_one]
  decide
theorem submittedPlan : (submitted sample).feasible sampleD sampleX := by
  dsimp only [submitted,sampleD,sampleX,sample]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_1 =>
    intro i
    refine ⟨0,?_⟩
    norm_num [Fin.forall_fin_succ,Fin.val_succ]
  case refine_2 =>
    intro i j hj
    refine ⟨1,?_⟩
    have e : j.val = 0 := by omega
    norm_num [e]
  case refine_10 =>
    intro s g
    refine ⟨1,by norm_num,?_,?_⟩
    · intro i
      have eq : (0 : Fin 1) = i := Subsingleton.elim _ _
      subst i
      refine ⟨2,?_⟩
      norm_num [Fin.forall_fin_succ,Fin.sum_univ_one,Fin.val_succ]
    · norm_num [Fin.forall_fin_succ,Fin.sum_univ_one,Fin.val_succ]
  case refine_11 =>
    intro s g
    refine ⟨fun _ => 1,1,?_⟩
    norm_num [Fin.forall_fin_succ,Fin.val_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  all_goals
    norm_num [Fin.forall_fin_succ,Fin.val_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  all_goals decide
theorem impossible (x : Plan sample) (hx : (model sample).feasible sampleD x) : False := by
  have a := (hx.1.1 0)
  have u := (hx.1.2.1 0 0)
  have v := (hx.1.2.1 0 1)
  have b := hx.1.2.2.1 0 0 1 (by decide)
  have eq : x.shared.stops 0 1 = true := a.2.2.2
  have hr : (x.shared.departure 0 1).val < (3:ℕ) := (x.shared.departure 0 1).isLt
  have lt : ((x.shared.departure 0 1).val:ℝ) < 3 := by exact_mod_cast hr
  have ar := a.2.2.1
  norm_num [clock,bit,sampleD,eq,ar] at u v b
  have nn : (0:ℝ) ≤ (x.shared.arrival 0 0).val := Nat.cast_nonneg _
  linarith
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model sample) (b:=submitted sample) sampleD sampleX legalData submittedPlan ?_ (h sample)
  rintro ⟨x,hx,_,_⟩
  exact impossible x hx
end
end LastDwell
#print axioms LastDwell.legalData
#print axioms LastDwell.submittedPlan
#print axioms LastDwell.impossible
#print axioms LastDwell.separation
