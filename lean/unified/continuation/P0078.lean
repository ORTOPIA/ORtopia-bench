import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

def P : Parameter := ⟨1,1,1,1⟩
def D : Input P := ⟨fun _ => (0:Fin 1), fun _ _ => 1,fun _ => 0,
    fun _ => 1,fun _ => 2,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,
    fun _ _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 1,fun _ _ _ => 0,fun _ _ => 1⟩
def X : Plan P := ⟨fun _ _ => true,fun _ _ => false,fun _ _ => false,
    fun _ _ => 0,fun _ _ => 1,fun _ _ _ => 0⟩
theorem valid : (model P).accepts D := by norm_num [model,D]
theorem usable : (model P).feasible D X := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t; rfl
  · intro t; change (0:ℝ) ≤ ∑ _ : Fin 1, (0:ℝ); simp
  · intro g i
    refine ⟨fun h => (lt_irrefl 1 h).elim,fun _ => ?_⟩
    change ((∑ _ : Fin 1,(0:ℝ))+0 ≤ (2-1)*1-(2-1)*0-max (1-1) 0*0) ∧
      ((∑ _ : Fin 1,(0:ℝ))+0 ≤ (2-1)*1-(2-1)*0-max (1-1) 0*0)
    norm_num
  · intro g
    change (∑ _ : Fin 1,(0:ℝ))+0 ≤ (2-1)*1-(2-1)*0
    norm_num
  · intro g i
    change (1:ℝ) ≤ 1+1 ∧ (1:ℝ)-1 ≤ 1 ∧ (1:ℝ)-1 = 0-0
    norm_num
  · intro g t
    change ((∑ i : T, if i.val ≤ t.val ∧ t.val < i.val + 1 then (0:ℝ) else 0) ≤ 1) ∧
      ((∑ i : T, if i.val ≤ t.val ∧ t.val < i.val + 1 then (0:ℝ) else 0) ≤ 1-1)
    norm_num
  · intro c l t
    let net (b : B P) := (∑ g, if D.bus g = b then X.output g t else 0) - D.demand b t
    change -(1:ℝ) ≤ ∑ b, (0:ℝ) * net b ∧ (∑ b, (0:ℝ) * net b) ≤ 1
    norm_num
  · norm_num [D,X]
  · intro g t
    change 0 ≤ (1:ℝ) ∧ 0 ≤ (0:ℝ) ∧ (1:ℝ) = 1*1+∑ _ : Fin 1,(0:ℝ)
    norm_num
  · exact fun _ => ⟨rfl,rfl⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.refOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y = X at hx
  subst y
  have h := hy.2.2.2.2.2.2.2.2.2.2.1 (0:Fin 1) (0:Fin 24)
  have h0 := h (by intro hh; have he := hh (1:Fin 24); norm_num at he)
  norm_num [X] at h0

#print axioms verified
