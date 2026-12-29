import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

abbrev P : Parameter := 1
def D : Input P := ⟨1,1,2,fun _ => 1,1,fun _ => 1,fun _ => 1⟩
def X : Plan P := ⟨0,fun _ _ => true,fun i => (i.val:ℝ),fun _ i => (i.val:ℝ),
  fun _ _ => 0,fun _ => 0,fun _ _ => false,fun _ _ _ => true,fun _ _ _ => false,
  fun _ _ i => decide (i.val = 1),fun _ _ i => decide (i.val = 1),
  fun _ _ => 0,fun _ _ _ => 0⟩
theorem valid : (model P).accepts D := by norm_num [model,D,P]
theorem usable : (submitted P).feasible D X := by
  unfold submitted
  norm_num [X,D,P,Fin.sum_univ_two,Fin.forall_fin_succ]
  decide
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.candOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y = X at hx
  subst y
  have h := (hy.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 0).1
  change (∑ _ : Fin 1,(1:ℝ)*1) ≤ 0+0 at h
  norm_num at h

#print axioms verified
