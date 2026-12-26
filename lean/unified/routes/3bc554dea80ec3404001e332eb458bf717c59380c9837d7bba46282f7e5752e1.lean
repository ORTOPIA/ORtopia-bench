import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
private def b27 (x : Bool) : ℝ := if x then 1 else 0
private theorem availability {n : Nat} {u : Bool} {m z : Fin n → Fin n → Bool} :
    (u = true ↔ ∀ i j, m i j = true → z i j = true) ↔
    (∀ i j, m i j = true → b27 u ≤ b27 (z i j)) ∧
    1 - (∑ i, ∑ j, if m i j then 1 - b27 (z i j) else 0) ≤ b27 u := by
  let g := fun i j => if m i j then 1 - b27 (z i j) else 0
  have gp (i j : Fin n) : 0 ≤ g i j := by
    dsimp only [g,b27]
    split_ifs <;> norm_num
  constructor
  · intro h
    constructor
    · intro i j he
      by_cases hu : u = true
      · simp [b27,hu,h.mp hu i j he]
      · simp only [b27, if_neg hu]
        split <;> norm_num
    · by_cases hu : u = true
      · rw [hu]
        have hi : 0 ≤ ∑ i, ∑ j, g i j := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => gp i j))
        exact sub_le_self 1 hi
      · have hm := mt h.mpr hu
        push_neg at hm
        obtain ⟨i,j,hm,hn⟩ := hm
        have eq : g i j = 1 := by simp [g,b27,hm,hn]
        have hi : g i j ≤ ∑ k, g i k :=
          Finset.single_le_sum (f := g i) (fun k _ => gp i k) (Finset.mem_univ j)
        have hj : (∑ k, g i k) ≤ ∑ l, ∑ k, g l k :=
          Finset.single_le_sum (f := fun l => ∑ k, g l k)
            (fun l _ => Finset.sum_nonneg (fun k _ => gp l k)) (Finset.mem_univ i)
        change 1 - (∑ l, ∑ k, g l k) ≤ b27 u
        rw [b27,if_neg hu]
        exact sub_nonpos.mpr (eq ▸ hi.trans hj)
  · rintro ⟨a,b⟩
    constructor
    · intro hu i j hm
      by_contra hz
      have v := a i j hm
      norm_num [b27,hz,hu] at v
    · intro ha
      have h0 : ∀ i j, g i j = 0 := by
        intro i j
        by_cases h : m i j = true
        · simp [g,h,ha i j h,b27]
        · simp [g,h]
      by_contra hn
      change 1 - (∑ i, ∑ j, g i j) ≤ b27 u at b
      norm_num [h0,b27,hn] at b

theorem effective (p : GParam) (d : GInput p) (diff : ∀ r, d.origin r ≠ d.dest r) :
    ∀ x : GPlan p, ((gold p).feasible d x ↔ (submitted p).feasible d x) ∧
      (gold p).observe d x = (submitted p).observe d x ∧ (gold p).value d x = (submitted p).value d x := by
  intro x
  have ind (i : N p) (t : Trip p) : (if i = d.origin t then (1 : ℝ) else if i = d.dest t then -1 else 0)
      = (if i = d.origin t then 1 else 0) - (if i = d.dest t then 1 else 0) := by
    by_cases h : i = d.origin t
    · subst i; simp [diff t]
    · by_cases g : i = d.dest t <;> simp [h,g,Ne.symm (diff t)]
  refine ⟨?_,rfl,?_⟩
  · constructor
    · rintro ⟨a,b,c,e,f,g,h,j,k,l,m,n,t⟩
      refine ⟨a,b,e,c,h,?_,fun r => ⟨t r,f r⟩,fun r u => (availability.mp (j r u)).1,
        fun r u => (availability.mp (j r u)).2,k,l,?_,n⟩
      · intro r i
        rw [add_comm,← ind]
        exact g r i
      · intro r u i v h0
        exact le_sub_iff_add_le.mp (m r u i v (Bool.eq_false_iff.mpr h0))
    · rintro ⟨a,b,e,c,h,g,f,j,k,l,m,n,t⟩
      refine ⟨a,b,c,e,fun r => (f r).2,?_,h,fun r u => availability.mpr ⟨j r u,k r u⟩,
        l,m,?_,t,fun r => (f r).1⟩
      · intro r i
        rw [ind,add_comm]
        exact g r i
      · intro r u i v h0
        exact le_sub_iff_add_le.mpr (n r u i v (Bool.eq_false_iff.mp h0))
  · dsimp only [gold,model,submitted]
    apply congrArg₂ (· + ·) rfl
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change d.weight (.inr r) * b27 (x.counted r a) * (d.pathCost r (.inl a) - d.fare) = d.weight (.inr r) * ((d.pathCost r (.inl a) - d.fare) * b27 (x.counted r a))
    ring
end
#print axioms effective


#check effective

#check effective
