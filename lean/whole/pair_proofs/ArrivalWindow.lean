import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace ArrivalWindow
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500
abbrev q : Parameter := ⟨1,1,fun _ => 0⟩
def d : Input q :=
  ⟨fun _ _ => 0,fun _ _ => 4,fun _ => false,fun _ => false,fun _ => 5/2,fun _ _ => 1,
   fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,1,1,10,100,10,fun _ => 0,
   fun _ _ => false,fun _ _ _ _ _ => false⟩
def trial (a : Nat) : Plan q :=
  ⟨fun _ i => if i.val=0 then a else a+4,fun _ _ => 0,fun _ _ => a+1,fun _ _ => a+2,
   fun _ _ => 1,fun _ _ => 1,fun _ _ => -1/2,fun _ _ _ => false,fun _ _ => false,
   fun _ _ => false⟩
def late : (submitted q).Raw d :=
  ⟨trial 8, fun _ _ _ => false, fun _ _ _ _ _ => false,
    fun _ _ i => decide (i.val=0 ∨ i.val=5),fun _ _ => 1⟩
theorem legalData : (model q).accepts d := by
  dsimp only [model,d,q]
  norm_num [Function.Injective,Train,Seg,Leg,Fin.forall_fin_succ,Fin.sum_univ_one]
theorem early : (model q).feasible d (trial 0) := by
  dsimp only [model,d,q,trial,ordering,trajectory,startSeg]
  norm_num [bit,Train,Seg,Leg,Fin.forall_fin_succ,Fin.sum_univ_one,Fin.exists_fin_succ,Fin.val_succ]
theorem submittedPlan : (submitted q).feasible d late := by
  dsimp only [submitted,d,trial,q,late]
  norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,Fin.exists_fin_succ,Fin.ext_iff]
theorem fare : (submitted q).value d late = 12 := by
  dsimp only [submitted,q,late,trial]
  norm_num [d,Fin.sum_univ_one,Fin.val_last]
theorem impossible (y : Plan q) (hy : (model q).feasible d y) (h : (model q).value d y = 12) : False := by
  have endtime := (hy.2.2.1 0 0).2.2.2.2.2.2.2.2.1
  have h1 : (y.enter 0 (Fin.last (q.extraLegs 0+1)) : ℝ) ≤ 10 := by
    exact_mod_cast (show y.enter 0 (Fin.last (q.extraLegs 0+1)) ≤ 10 from endtime)
  dsimp only [model,q] at h h1
  norm_num [Train,Fin.sum_univ_one] at h
  linarith
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model q) (b:=submitted q) d late legalData submittedPlan ?_ (h q)
  rintro ⟨y,hy,_,hv⟩
  exact impossible y hy (hv.trans fare)
end
end ArrivalWindow
#print axioms ArrivalWindow.legalData
#print axioms ArrivalWindow.early
#print axioms ArrivalWindow.submittedPlan
#print axioms ArrivalWindow.fare
#print axioms ArrivalWindow.impossible
#print axioms ArrivalWindow.separation
