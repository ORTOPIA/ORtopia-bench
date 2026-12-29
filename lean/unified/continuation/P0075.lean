import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

def P : Parameter := ⟨1,1,fun _ => 1⟩
def D : Input P := ⟨fun _ _ _ => true, fun _ _ => false, fun _ _ => 1,2,2⟩
def X : Raw P := ⟨⟨fun _ _ _ => true,fun _ => 2,fun _ => 1⟩,
    fun _ _ => true,fun _ _ _ => false,3⟩

theorem valid : (model P).accepts D := by
  refine ⟨by norm_num [D],by norm_num [D],by simp [D],⟨fun _ => 0,by simp [D]⟩,?_⟩
  intro x _ _ _ i j r h
  exact (h.1.ne (Subsingleton.elim (α := Fin 1) i j)).elim

theorem usable : (model P).feasible D X := by
  refine ⟨⟨fun _ _ _ _ => rfl,?_,?_,?_,?_,by norm_num [X],by simp [D]⟩,?_⟩
  · intro i g
    change (∑ _ : Fin 1, (1 : Nat)) = 1
    simp
  · intro i r
    change (∑ _ : Fin 1, (1 : Nat)) = 1
    simp
  · intro i g
    change (∑ _ : Fin 1, (1 : ℝ)*(↑(1:Nat) : ℝ)) ≤ 1
    simp
  · norm_num [X]
  · intro i j r h
    exact (h.1.ne (Subsingleton.elim (α := Fin 1) i j)).elim

theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.refOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y.1 = X.toPlan at hx
  have h := hy.2.2.2.2.2.2.1 (0 : Fin 1)
  rw [hx] at h
  norm_num [X,D] at h

#print axioms verified
