import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨1,1,1,2⟩
private def d : Input p := ⟨fun _ => true,fun _ _ => true,fun _ _ => true,fun _ _ => true,fun _ _ => false,
 fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,
 fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,0,0,fun _ => 1,fun _ => 1,1,0,1,fun _ => 0,
 fun _ => 0,0,fun _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
private def x : Plan p := ⟨fun _ _ _ => true,fun _ _ _ => true,fun _ _ _ => false,
 fun _ _ => true,fun _ n _ => decide (n.val = 1),fun _ _ _ => false,
 fun _ _ _ => 0,fun _ _ _ => 0,fun _ => 0,fun _ _ => 0,fun _ => true,fun _ => 0⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := ⟨fun _ => zero_lt_one,fun _ => rfl⟩
  have hx : (model p).feasible d x := by
    have oneS (f : Site p → ℝ) : (∑ a, f a) = f 0 := Fin.sum_univ_one f
    have twoH (f : Hour p → ℝ) : (∑ a, f a) = f 0 + f 1 := Fin.sum_univ_two f
    refine ⟨?_,?_,?_,?_⟩ <;>
      norm_num [network,connection,socOk,stationOk,energy,inbound,outbound,chargingTime,ready,
       d,x,bit,oneS,twoH,p,Hour,Trip,Site,Bus,Fin.sum_univ_one,Fin.sum_univ_two]
    constructor <;> intro n <;> split_ifs <;> norm_num
  obtain ⟨y,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change (y : Plan p) = x at eq
  subst y
  have bad := (hy.1 0 1 0 (by change ¬ ∃ i : ℕ, 1=2*i; omega)).2.1
  cases bad
#print axioms verified
end
