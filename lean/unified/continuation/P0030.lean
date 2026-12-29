import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

def P : Parameter := ⟨1,1,1,1⟩
def D : Input P := ⟨fun _ => 1,fun _ _ _ => 1,1,1,fun _ => 1,
    fun i => if i = 0 then 1 else 0,1,1,fun _ => 1,fun _ => 1,fun _ => 1⟩
def X : Plan P := ⟨fun _ => false,fun _ _ _ => true,fun _ _ _ => 2,
  fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ _ => 1,fun _ _ _ => 0⟩
def e : Edge P := ⟨(0,1),by decide⟩
theorem ue (a : Edge P) : a = e := by
  rcases a with ⟨⟨i,j⟩,h⟩
  change i.val < j.val at h
  have hj : j.val < 2 := j.isLt
  exact Subtype.ext (Prod.ext (Fin.ext (show i.val = 0 by omega)) (Fin.ext (show j.val = 1 by omega)))
theorem valid : (model P).accepts D := by norm_num [model,D,P,S]
theorem usable : (model P).feasible D X := by
  refine ⟨?_,?_,by simp [X],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t s
    rw [Subsingleton.elim (α:=Fin 1) t 0]
    change ((1:ℝ) + 0 = (∑ _ : Fin 1, ∑ _ : Fin 1, (1:ℝ)) + 0) ∧
      (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ _ * (0:ℝ)
    simp
  · intro i t s
    rw [Subsingleton.elim (α:=Fin 1) t 0,Subsingleton.elim (α:=Fin 1) i 0]
    change ((0:ℝ) + (∑ _ : Fin 1,(1:ℝ)) + 0 = 1+0) ∧
        (0:ℝ)+1 ≤ 1 ∧ (0:ℝ) ≤ 0
    simp
  · intro k t s
    change (∑ _ : Fin 1,(1:ℝ)) ≤ 1 * 1
    simp
  · intro i k t s
    change 0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ min (min 1 1) (∑ u : Fin 1, if t ≤ u then (1:ℝ) else 0) * 1
    rw [Subsingleton.elim (α:=Fin 1) t 0]
    simp
  · intro i t; change (∑ _ : Fin 1,(1:ℝ)) ≤ 1; simp
  · intro i k t
    rw [Finset.sum_eq_single e]
    · have hi : i.val < 2 := i.isLt
      have hx : e.val.1 = i ∨ e.val.2 = i := by
        rcases (show i.val = 0 ∨ i.val = 1 by omega) with ha|ha
        · left; exact Fin.ext ha.symm
        · right; exact Fin.ext ha.symm
      rw [if_pos hx]
      change (↑(2:Nat):ℝ) = 2*1
      norm_num
    · intro a _ h; exact (h (ue a)).elim
    · simp
  · intro g j k t h hc _
    have hh : (insert 0 g).card ≤ 2 := by simpa [N,P] using Finset.card_le_univ (insert 0 g)
    rw [Finset.card_insert_of_not_mem h] at hh
    omega
  · intro i k t; exact le_rfl
  · intro a k t; rw [ue a]
    exact ⟨by change (2:Nat) ≤ 2; exact le_rfl,fun h => (h rfl).elim⟩
  · intro k l hl
    have h : l.val < 1 := l.isLt
    omega

theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.refOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y = X at hx
  subst y
  exact Bool.noConfusion (hy.2.2.2.2.2.1 (0:Fin 1) (0:Fin 1) (0:Fin 1) rfl)

#print axioms verified
