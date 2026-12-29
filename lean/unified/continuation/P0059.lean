import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

open MeasureTheory Classical
attribute [local instance] Classical.propDecidable
def P : Parameter := ⟨1⟩
def D : Input P := ⟨fun _ => 1,fun _ => 1,fun _ _ => 0⟩
def zeroAction : Action P := fun _ _ => 0
def used (a : Action P) (i : I P) : Nat :=
  2*a i i + ∑ j, if j ≠ i then a (min i j) (max i j) else 0
def ok (v : Count P) (a : Action P) : Prop :=
  (∀ i j, a i j = a j i) ∧ ∀ i, used a i ≤ v i
def possible (v : Count P) (tag : I P × Bool) : Prop := tag.2 = true ∨ v tag.1 ≥ 1
def inc (v : Count P) (tag : I P × Bool) : Count P :=
  fun i => if i = tag.1 then (if tag.2 then v i + 1 else v i - 1) else v i
def advance (v : Count P) (s : Step P) (w : Count P) : Prop :=
  possible v s.1.2 ∧ ok (inc v s.1.2) s.2 ∧ w = fun i => inc v s.1.2 i - used s.2 i
def can {n : Nat} (hist : Fin n → Step P) (e : Event P) (v : Count P) : Prop :=
  ∃ z : Nat → Count P, z 0 = (fun _ => 0) ∧
    (∀ i : Fin n, advance (z i.val) (hist i) (z i.val.succ)) ∧
    possible (z n) e.2 ∧ v = inc (z n) e.2
def output {n : Nat} (hist : Fin n → Step P) (e : Event P) (a : Action P) : ℝ :=
  if ∃ v, can hist e v then (if a = zeroAction then 1 else 0) else 0
def policy : Plan P := ⟨fun _ h e => output h e⟩
def X : (submitted P).Raw D := ⟨policy,fun _ _ _ _ _ => 0⟩

theorem okZero (v : Count P) : ok v zeroAction := by
  simp [ok,used,zeroAction]
theorem valid : (model P).accepts D := by norm_num [model,D,P]
theorem usable : (submitted P).feasible D X := by
  refine ⟨⟨okZero (fun _ => 0),?_,?_,?_⟩,?_,rfl,?_⟩
  · funext i; simp
  · intro v a h i
    exact Nat.sub_add_cancel (h.2 i)
  · intro v i h
    simp [h]
  · intro n hist e
    refine ⟨rfl,?_,?_⟩
    · intro hv
      change ∃ v, can hist e v at hv
      change (∑' a, output hist e a) = 1
      simp [output,hv]
    · intro a
      change if ∃ v, can hist e v ∧ ok v a then
        0 ≤ output hist e a ∧ output hist e a ≤ 1 else output hist e a = 0
      split
      · unfold output; split_ifs <;> simp
      · rename_i neg
        unfold output
        split
        · rename_i h
          obtain ⟨v,hv⟩ := h
          apply if_neg
          intro he
          subst a
          exact neg ⟨v,hv,okZero v⟩
        · rfl
  · intro n
    funext m hist v t
    simp only [X,D,zero_mul,mul_zero,ite_self,Finset.sum_const_zero,
      tsum_zero,integral_zero]

theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.candOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y.policy = policy at hx
  let bad : Path P := fun _ => ⟨(1,(0:Fin 1),false),zeroAction⟩
  have h := (hy.2.2.1 0 bad).2.2
  have no (hist : Fin 0 → Step P) : ¬ ∃ v, can hist (bad 0).1 v := by
    rintro ⟨v,z,hz,_,hbad,_⟩
    simp [possible,bad,hz] at hbad
  rw [hx] at h
  simp [policy,output,no] at h

#print axioms verified
