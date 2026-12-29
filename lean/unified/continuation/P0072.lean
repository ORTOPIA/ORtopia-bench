import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

def P : Parameter := ⟨1,1,1⟩
def via (a b : Option (Fin 1)) : Bool := decide (a ≠ b)
def inst : Input P := ⟨via,fun _ => false,fun _ _ => false,
    fun i j => if i = j then 0 else 1,fun _ _ => 1,fun _ => 1,
    fun _ => 1,1,fun _ => 1,1,2,1,fun _ => 4,1,1,fun _ => 2,
    fun _ => 4,fun i j => if j = some i then 0 else 4,fun _ _ => 4,fun _ _ _ => 4,fun _ _ => 4⟩
def X : Plan P := ⟨fun _ => via,fun _ _ => false,fun _ _ => false,fun _ _ => false,
    fun _ _ => false,fun _ _ => 1,fun v => if v = none then 3 else 1,fun _ => 1⟩

theorem allO (f : Option (Fin 1) → Prop) : (∀ x, f x) ↔ f none ∧ f (some 0) := by
  refine ⟨fun h => ⟨h _,h _⟩,?_⟩
  rintro ⟨a,b⟩ (_|i)
  · exact a
  · rw [Subsingleton.elim i 0]; exact b

theorem sumO (f : Option (Fin 1) → ℝ) : (∑ x, f x) = f none + f (some 0) := by
  have h : (Finset.univ : Finset (Option (Fin 1))) = {none,some 0} := by decide
  rw [h,Finset.sum_pair (by simp)]
theorem valid : (model P).accepts inst := by intro i; simp [inst,via]
theorem usable : (submitted P).feasible inst X := by
  unfold submitted
  norm_num [X,inst,via,P,allO,sumO,Fin.forall_fin_succ]
  have uniq (i j : Fin P.customers) : i = j := Subsingleton.elim (α := Fin 1) i j
  have sum0 (i : Fin P.customers) :
      (∑ j, if j = i then (0:ℝ) else 1) = 0 := by
    exact Finset.sum_eq_zero (fun j _ => if_pos (uniq j i))
  refine ⟨?_,sum0,?_,?_,?_,?_,?_,?_⟩
  · intro i; split <;> norm_num
  · intro i
    cases i with
    | none => norm_num
    | some i =>
      simp
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [uniq j i]
  · intro i; rw [sum0]; norm_num
  · intro i; rw [sum0]; norm_num
  · intro i j h
    cases j with
    | none => norm_num
    | some j => exact (h (congrArg some (uniq i j))).elim
  · intro i; rw [sum0]
  · intro i; split <;> norm_num
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.candOnly (a := model P) (b := submitted P) inst X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y = X at hx
  subst y
  have h := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (0:Fin 1) (some (0:Fin 1))
  change (1:ℝ)+1+0-1 ≤ 0*(1-_) at h
  norm_num at h

#print axioms verified
