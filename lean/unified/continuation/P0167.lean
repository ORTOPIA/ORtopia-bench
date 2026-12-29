import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

variable {p : Parameter}

private lemma lag1 (x : Period p → ℝ) (h : ℝ) (t : Period p) :
    lag x (fun _ => h) t 1 = if t.val = 0 then h else
      ∑ j : Period p, if j.val + 1 = t.val then x j else 0 := by
  by_cases ht : t.val = 0
  · simp [lag,ht]
  · let k : Period p := ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    rw [if_neg ht,Finset.sum_eq_single k]
    · rw [if_pos (by dsimp [k];omega)]
      simp [lag,show 1 ≤ t.val by omega,k]
    · intro j _ hj
      exact if_neg (fun he => hj (Fin.ext (by dsimp [k];omega)))
    · simp

private lemma lagB (x : Period p → Bool) (h : Bool) (t : Period p) :
    bit (lag x (fun _ => h) t 1) = if t.val = 0 then bit h else
      ∑ j : Period p, if j.val + 1 = t.val then bit (x j) else 0 := by
  rw [← lag1 (fun j => bit (x j)) (bit h) t]
  simp only [lag]
  split <;> rfl

private lemma lagSum (x : Period p → ℝ) (h : Nat → ℝ) (t : Period p) (m : Nat) :
    (∑ k : Fin m, lag x h t k.val) =
      (∑ k : Fin m, if t.val+1+k.val < m then h k.val else 0) +
      (∑ i : Period p, if i.val ≤ t.val ∧ t.val < i.val + m then x i else 0) := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  have splitSum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
    (fun k => t.val < k.val) (fun k => lag x h t k.val)
  rw [← splitSum]
  congr 1
  · apply Finset.sum_bij (fun k _ => (⟨k.val-t.val-1,by omega⟩ : Fin m))
    · intro k hk; simp at hk; simp;omega
    · intro k hk j hj he
      simp at hk hj
      have hl := congrArg Fin.val he
      dsimp at hl
      exact Fin.ext (by omega)
    · intro j hj
      simp at hj
      exact ⟨⟨t.val+1+j.val,hj⟩,by simp;omega,Fin.ext (by dsimp; omega)⟩
    · intro k hk
      simp at hk
      simp [lag,not_le.mpr hk]
  · apply Finset.sum_bij (fun k _ => (⟨t.val-k.val,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : Period p))
    · intro k hk
      simp at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change t.val-k.val ≤ t.val ∧ t.val < t.val-k.val+m
      omega
    · intro k hk j hj he
      simp at hk hj
      have hl := congrArg Fin.val he
      dsimp at hl
      exact Fin.ext (by omega)
    · intro j hj
      simp at hj
      exact ⟨⟨t.val-j.val,by omega⟩,by simp,Fin.ext (by dsimp;omega)⟩
    · intro k hk
      simp at hk
      simp [lag,hk]

private lemma feasEq (d : Input p) (_ : (model p).accepts d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  change feasible d x ↔ _
  simp only [feasible,thermalOk,lagSum,lagB,lag1]
  unfold submitted
  simp only [bit,ge_iff_le,Gen,Period,Bus,Line,Store,mul_comm]
  constructor
  · rintro ⟨T,W,S,A,F,B⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,A,?_,?_,?_⟩
    · intro t
      exact ⟨fun g => ⟨(T g t).1,(T g t).2.1,(T g t).2.2.2.2.2.1⟩,
        fun u => ⟨(S u t).1,(S u t).2.2.1⟩,fun w => ⟨(W w t).1,(W w t).2.1⟩,
        fun b => ⟨(B b t).1,(B b t).2.2.1⟩⟩
    · exact fun g t => (T g t).2.2.1
    · exact fun g t => (T g t).2.2.2.1
    · exact fun g t => (T g t).2.2.2.2.1
    · exact fun g t => (T g t).2.2.2.2.2.2.1
    · exact fun g t => (T g t).2.2.2.2.2.2.2.1
    · exact fun g t => ⟨(T g t).2.2.2.2.2.2.2.2.1,(T g t).2.2.2.2.2.2.2.2.2.1⟩
    · exact fun g t => (T g t).2.2.2.2.2.2.2.2.2.2.1
    · exact fun g t => (T g t).2.2.2.2.2.2.2.2.2.2.2
    · exact fun w t => (W w t).2.2
    · exact fun u t => (S u t).2.2.2.2.2.2
    · exact fun u t => ⟨(S u t).1,(S u t).2.1,(S u t).2.2.1,(S u t).2.2.2.1⟩
    · exact fun u t => ⟨(S u t).2.2.2.2.1,(S u t).2.2.2.2.2.1⟩
    · exact fun l t => (F l t).1
    · exact fun l t => (F l t).2
    · exact fun b t => ⟨(B b t).1,(B b t).2.1⟩
    · exact fun b t => ⟨(B b t).2.2.1,(B b t).2.2.2.1⟩
    · exact fun b t => (B b t).2.2.2.2
  · rintro ⟨N,C,U,D,G,P,L,R,H,W,S,Q,M,F,I,A,Y,Z,B⟩
    refine ⟨?_,?_,?_,A,fun l t => ⟨F l t,I l t⟩,?_⟩
    · intro g t
      exact ⟨((N t).1 g).1,((N t).1 g).2.1,C g t,U g t,D g t,((N t).1 g).2.2,G g t,
        P g t,(L g t).1,(L g t).2,R g t,H g t⟩
    · exact fun w t => ⟨((N t).2.2.1 w).1,((N t).2.2.1 w).2,W w t⟩
    · exact fun u t => ⟨(Q u t).1,(Q u t).2.1,(Q u t).2.2.1,(Q u t).2.2.2,(M u t).1,(M u t).2,S u t⟩
    · exact fun b t => ⟨(Y b t).1,(Y b t).2,(Z b t).1,(Z b t).2,B b t⟩

private lemma valEq (d : Input p) (_ : (model p).accepts d) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  unfold model submitted
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,add_assoc]

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers (a := model p) (b := submitted p) rfl
  · intro d hd x hx
    exact ⟨x,(feasEq d hd x).mp hx,rfl,(valEq d hd x).symm⟩
  · intro d hd x hx
    exact ⟨x,(feasEq d hd x).mpr hx,rfl,valEq d hd x⟩
#print axioms verified
end
