import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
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
open scoped BigOperators

set_option maxHeartbeats 5000000
theorem effective : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  have ok : ∀ (d : GInput p) (x : GPlan p), (gold p).accepts d →
      ((gold p).feasible d x ↔ (submitted p).feasible d x) := by
    intro d x hd
    exact Iff.rfl
  have price : ∀ (d : GInput p) (x : GPlan p), (gold p).accepts d → (gold p).feasible d x →
      (gold p).value d x = (submitted p).value d x := by
    intro d x hd hx
    unfold gold WholeReference.model submitted
    dsimp only
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    let dur := fun n : ℕ => ∑ k : Fin p.nJob, if k.val = n then (d.duration s k : ℤ) else 0
    let ap := fun n : ℕ => ∑ k : Fin p.nJob, if k.val = n then x.nextAppointment k else 0
    let run := Nat.rec (motive := fun _ => ℤ) 0 (fun n z => max (ap n) (z+dur n))
    let finish := fun n : ℕ => run n + dur n
    let score := fun k n : ℕ =>
      (∑ j : Fin p.nJob, if j.val+1 = k then x.nextAppointment j else 0) +
      ∑ j : Fin p.nJob, if k ≤ j.val ∧ j.val ≤ n then (d.duration s j : ℤ) else 0
    have nonneg : ∀ n, 0 ≤ dur n := by
      intro n
      refine Finset.sum_nonneg (fun j _ => ?_)
      split <;> simp
    have base : score 0 0 = dur 0 := by
      simp [score,dur]
    have last : ∀ n, score (n+1) (n+1) = ap n + dur (n+1) := by
      intro n
      simp only [score,ap,dur,Nat.add_right_cancel_iff]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> first | rfl | omega
    have advanceScore : ∀ k n, k ≤ n → score k (n+1) = score k n + dur (n+1) := by
      intro k n hk
      simp only [score,dur,add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> omega
    have envelope : ∀ n, 0 ≤ finish n ∧ (∀ k ≤ n, score k n ≤ finish n) ∧
        ∃ k ≤ n, score k n = finish n := by
      intro n
      induction n with
      | zero =>
        change 0 ≤ 0+dur 0 ∧ (∀ k ≤ 0,score k 0 ≤ 0+dur 0) ∧ ∃ k ≤ 0, score k 0 = 0+dur 0
        simp [base,nonneg]
      | succ n ih =>
        have recur : finish (n+1) = max (ap n) (finish n) + dur (n+1) := rfl
        rw [recur]
        refine ⟨add_nonneg (ih.1.trans (le_max_right _ _)) (nonneg _),?_,?_⟩
        · intro k hk
          rcases Nat.eq_or_lt_of_le hk with h|h
          · rw [h,last]
            exact add_le_add (le_max_left _ _) le_rfl
          · rw [advanceScore k n (by omega)]
            exact add_le_add ((ih.2.1 k (by omega)).trans (le_max_right _ _)) le_rfl
        · rcases le_total (finish n) (ap n) with h|h
          · exact ⟨n+1,le_rfl,by rw [last,max_eq_left h]⟩
          · obtain ⟨k,hk,e⟩ := ih.2.2
            exact ⟨k,by omega,by rw [advanceScore _ _ hk,e,max_eq_right h]⟩
    let value := fun k : Fin p.nJob => if k ≤ i then
       (∑ j : Fin p.nJob, if j.val+1 = k.val then (x.nextAppointment j : ℝ) else 0) +
       (∑ j : Fin p.nJob, if k ≤ j ∧ j ≤ i then (d.duration s j : ℝ) else 0) else 0
    have ok : ∀ k : Fin p.nJob, k ≤ i → value k = (score k.val i.val : ℝ) := by
      intro k h
      simp only [value,if_pos h]
      simp only [score,Int.cast_add,Int.cast_sum,Int.cast_ite,Int.cast_zero,
        Int.cast_natCast,Fin.le_def]
    have top : ∀ k, value k ≤ (finish i.val : ℝ) := by
      intro k
      by_cases h : k ≤ i
      · rw [ok k h]
        exact_mod_cast (envelope i.val).2.1 _ h
      · simp only [value,if_neg h]
        exact_mod_cast (envelope i.val).1
    letI : Nonempty (Fin p.nJob) := ⟨i⟩
    have supEq : sSup (Set.range value) = (finish i.val : ℝ) := by
      apply le_antisymm
      · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨k,rfl⟩; exact top k)
      · obtain ⟨k,hk,e⟩ := (envelope i.val).2.2
        have kt := lt_of_le_of_lt hk i.isLt
        refine le_csSup ⟨_,by rintro _ ⟨j,rfl⟩; exact top j⟩ ⟨⟨k,kt⟩,?_⟩
        rw [ok _ hk]
        exact congrArg (fun z : ℤ => (z:ℝ)) e
    have durAt : dur i.val = (d.duration s i : ℤ) := by
      simp [dur,← Fin.ext_iff]
    rw [supEq]
    simp only [finish,durAt,Int.cast_max,Int.cast_zero,Int.cast_sub,neg_sub]
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x hx => ⟨x,(ok d x hd).mp hx,rfl,(price d x hd hx).symm⟩
  · intro d hd x hx
    have h := (ok d x hd).mpr hx
    exact ⟨x,h,rfl,price d x hd h⟩

end
#print axioms effective

#check effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check effective
