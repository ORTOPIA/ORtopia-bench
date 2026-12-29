import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

def P : Parameter := ⟨1,1⟩
def D : Input P := ⟨fun _ => 1, 2, fun _ => 2, fun _ => 1, 0, 1,fun _ => 1,fun _ _ => 1⟩
def a : Arc P := ⟨(0,1),by decide⟩
def c : Arc P := ⟨(1,0),by decide⟩
def X : Plan P := ⟨fun _ => true,fun _ i => if i = a then 1 else 0,
    fun _ _ => 0,fun _ _ => 0⟩
theorem enumA : (Finset.univ : Finset (Arc P)) = {a,c} := by
  ext i
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  rcases i with ⟨⟨i,j⟩,h⟩
  change i ≠ j at h
  have hi : i.val < 2 := i.isLt
  have hj : j.val < 2 := j.isLt
  have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
  rcases (show i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val = 0 by omega) with h|h
  · left; exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · right; exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

theorem valid : (model P).accepts D := by
  norm_num [model,D,P,S]
theorem usable : (submitted P).feasible D X := by
  have h0 (i : J P) : i = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) i 0
  have ac : a ≠ c := by decide
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; rw [h0 i,enumA,Finset.sum_pair ac]; norm_num [a,c,P,X]
  · intro i; rw [h0 i,enumA,Finset.sum_pair ac]; norm_num [a,c,P,X]
  · intro g h
    have bound : g.card ≤ 1 := by simpa [P,J] using Finset.card_le_univ g
    omega
  · intro i j h
    exact (h.ne (congrArg Fin.val ((h0 i).trans (h0 j).symm))).elim
  · intro s i; norm_num [D,X]; split <;> norm_num
  · intro s i; rw [h0 i,enumA]; norm_num [D,X,a,c,P]
  · intro i
    refine ⟨0,?_⟩
    norm_num [D,X]

def mirroredSum (select : Arc P → Prop) (cost : Arc P → ℝ) : ℝ := by
  classical
  exact ∑ i, if select i then cost i else 0

theorem asSum (select : Arc P → Prop) [DecidablePred select] (cost : Arc P → ℝ) :
    mirroredSum select cost = ∑ i, if select i then cost i else 0 := by
  unfold mirroredSum
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : select i <;> simp [h]

theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.candOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y = X at hx
  subst y
  have h := (hy.2.2.2.2 (0 : Fin 1) (0 : Fin 1)).1
  change mirroredSum (fun i => i.val.1 = (1 : Fin 2)) (X.loadOn (0:Fin 1)) -
     mirroredSum (fun i => i.val.2 = (1 : Fin 2)) (X.loadOn (0:Fin 1)) =
       (1:ℝ) + 0 - 0 at h
  rw [asSum,asSum,enumA] at h
  norm_num [D,X,a,c,P] at h

#print axioms verified
