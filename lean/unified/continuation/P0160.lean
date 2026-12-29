import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨1,0,1⟩
private def d : Input p := ⟨fun _ => false,fun i j => decide (i.val < j.val),fun _ => false,
 fun _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ => 0,fun _ => 0,
 fun _ => 0,fun _ => 0,fun _ => 0,fun _ => -1,fun _ => 1,fun _ => -1,fun _ => -1,
 fun _ => 0,fun _ => 0,fun _ => 0,0,0⟩
private def x : Plan p := fun _ => ⟨fun i j => decide (i.val < j.val),fun _ => false,
 fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => -1,fun _ => 0,fun _ => 0⟩
private lemma all2 (f : Node p → Prop) : (∀ i, f i) ↔ f 0 ∧ f 1 := by
  refine ⟨fun h => ⟨h 0,h 1⟩,fun h i => ?_⟩
  fin_cases i
  exact h.1
  exact h.2
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    change legal d
    norm_num [legal,d,depot,terminal,all2,p,Node]
    decide
  have hx : (model p).feasible d x := by
    constructor
    · intro v
      norm_num [routeOk,chargeOk,chargeTime,depot,terminal,outflow,inflow,bit,d,x,all2,p,Node,Fin.sum_univ_two]
      refine ⟨by decide, by decide, by exact fun e => (e rfl).elim, ?_⟩
      intro S h0 h1
      exact ⟨fun hS => (h0 hS).elim, fun hS => (h1 hS).elim⟩
    · intro i hi; cases hi
  obtain ⟨y,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change (y : Plan p) = x at eq
  subst y
  have bad := (hy.1 0 0).2.1
  norm_num [x,p] at bad
#print axioms verified
end
