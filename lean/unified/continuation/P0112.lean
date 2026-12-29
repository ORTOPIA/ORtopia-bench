import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨3,1,1⟩
private def d : Input p := ⟨fun i j => decide (i ≠ j),fun _ _ => 0,fun _ _ => 0,
 fun _ => 0,fun _ => 2,fun _ => 0,fun _ => 1,fun _ => 1,fun _ => 1,0,1,0,0,0,0⟩
private def x : Plan p := ⟨fun i j _ => decide (i.val + 1 = j.val),
 fun i j _ _ => decide (i=0 ∧ j=1),fun _ _ => 0,fun _ _ => 1,
 fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ _ => false,fun _ _ => true,fun _ _ => 0⟩
private lemma all3 (f : Fin 3 → Prop) : (∀ i, f i) ↔ f 0 ∧ f 1 ∧ f 2 := by
  refine ⟨fun h => ⟨h 0,h 1,h 2⟩,fun h i => ?_⟩
  fin_cases i
  exact h.1
  exact h.2.1
  exact h.2.2
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    norm_num [model,d,p,N,all3]
    decide
  have hx : (submitted p).feasible d x := by
    have three (f : Fin p.nodes → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 := Fin.sum_univ_three f
    have only1 (f : Fin p.vehicles → Prop) : (∀ i, f i) ↔ f 0 := ⟨fun h => h 0,fun h i => (Subsingleton.elim (0 : Fin p.vehicles) i) ▸ h⟩
    unfold submitted
    simp only [three,only1,all3]
    norm_num [show (0:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 1 by decide,d,x,p,N,K,R,all3,Fin.sum_univ_three,Fin.sum_univ_one]
  obtain ⟨y,hy,eq,_⟩ := ((h p).2 d hd _ _).mpr ⟨x,hx,rfl,rfl⟩
  change (y : Plan p) = x at eq
  subst y
  have bad := hy.2.1.2.2.2.1 0
  norm_num [d,x,p] at bad
#print axioms verified
end
