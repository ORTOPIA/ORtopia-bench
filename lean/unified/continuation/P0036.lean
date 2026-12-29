import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference
open scoped BigOperators
noncomputable section

def P : Parameter := ⟨1,1,1,0,0⟩
def D : Input P := ⟨fun _ => 0,fun _ _ => 0,fun _ => 1,
    fun _ _ _ => 0,fun _ x => if x (0:Fin 1) = 0 then -1 else 0,
    fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 0,
    fun f => |f (0:Fin 1)|,0,1/2,0⟩
def X : Plan P := ⟨fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => true,
    0,fun _ => 0,fun _ => 0,0⟩
theorem valid : (model P).accepts D := by
  refine ⟨by norm_num [D],by norm_num [D],by norm_num [D],⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro x
    change 0 ≤ |x (0:Fin 1)| ∧ (|x (0:Fin 1)| = 0 ↔ ∀ i, x i = 0)
    rw [abs_eq_zero]
    refine ⟨abs_nonneg _,?_,fun h => h _⟩
    intro h i
    rw [Subsingleton.elim (α:=Fin 1) i 0]; exact h
  · intro x y
    exact abs_add _ _
  · intro a x
    exact abs_mul _ _
  · intro v _
    constructor
    · intro δ h
      refine ⟨v,δ/2,by linarith,by linarith,?_,?_⟩
      · simp [h]
      · norm_num [inPoly,dot,D]
    · intro i ε h
      refine ⟨ε,h,?_⟩
      rintro q t ⟨ht,ht',_,_⟩
      simp [lhs,rhs,ht.ne',D,h]
      split <;> simp [abs_of_pos ht,ht',h]
  · intro x _ i
    rfl
  · intro x _
    simp [D,dot]
theorem usable : (submitted P).feasible D X := by
  unfold submitted
  norm_num [D,X,P]
  intro ε h
  have hv : 0 < ε/2 := by linarith
  have hl : ε/2 < ε := by linarith
  refine ⟨fun _ => ε/2,1,0,?_⟩
  norm_num [hv.ne',h,abs_of_pos hv,hl]

theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.candOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y = X at hx
  subst y
  have h := (hy.2.2.2 (0:Fin 1)).2.2.2.2.2.2.2.2 (0:Fin 1)
  norm_num [dot,lhs,rhs,D,X,bit,P] at h

#print axioms verified
