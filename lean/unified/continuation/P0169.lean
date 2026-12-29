import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨0,fun _ => 0,0,0⟩
private def d : Input p := ⟨fun _ => 0,fun _ => 0,fun _ => ∅,
 fun _ _ => 0,1,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,fun _ => 0,
 0,fun _ _ => 0,fun _ _ => 0,∅,∅,∅,
 fun _ _ _ => 0,fun _ _ _ => 0,fun _ => 0,fun _ => 0,fun _ _ _ _ => 0,fun _ _ _ _ => 0,
 fun _ _ _ => false,fun _ _ _ => false,fun _ _ _ => 1,fun _ => 0,fun _ _ => false,fun _ _ _ _ => 1,fun _ _ _ _ => 2⟩
private def x : Plan p := ⟨fun _ _ _ _ => 1,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => false⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := ⟨fun k => Fin.elim0 k,fun _ _ _ => zero_le_one,fun _ => le_rfl⟩
  have hx : (model p).feasible d x := by
    change feasible d x
    have H (a t : Period p) : a = t := Subsingleton.elim (α := Fin 1) a t
    have oneT (f : Period p → ℝ) : (∑ a, f a) = f 0 := Fin.sum_univ_one f
    refine ⟨?_,?_,?_,?_,fun i => Fin.elim0 i,fun k => Fin.elim0 k⟩
    · intro a t
      rw [H a t,if_pos le_rfl]
      have z := H t 0
      subst t
      norm_num [d,x,holding,priorHolding,oneT]
    · intro a e s
      have z := H a 0
      subst a
      norm_num [d,x,priorHolding,oneT]
    · intro t
      norm_num [d,x,periodProfit,segmentProfit,gasCost,electricityCost,fuelUse]
    · intro t j
      norm_num [d,x,holding,priorHolding]
  obtain ⟨y,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change (y : Plan p) = x at eq
  subst y
  have bad := hy.1 0 0 0 0
  rw [if_neg (by decide)] at bad
  exact one_ne_zero bad
#print axioms verified
end
