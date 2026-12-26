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
open scoped BigOperators
open private WholeReference.bit WholeReference.before from WholeReference
variable {p : GParam}
theorem prior {A : Type} (a : A) (x : Period p → A) (f : A → ℝ) (t : Period p) :
    f (WholeReference.before a x t) = if t.val+1 = 1 then f a else
      ∑ i : Period p, if i.val+1+1=t.val+1 then f (x i) else 0 := by
  unfold WholeReference.before
  split
  · rename_i e
    rw [if_pos (by omega)]
  · rename_i j e
    let k : Period p := ⟨j, by have := t.isLt; unfold Period at t; omega⟩
    rw [if_neg (by omega),Finset.sum_eq_single k]
    · rw [if_pos (by dsimp [k]; omega)]
    · intro i _ ne
      apply if_neg
      intro q
      apply ne
      apply Fin.ext
      dsimp [k]
      omega
    · exact fun he => (he (Finset.mem_univ k)).elim

theorem priorP (a : ℝ) (x : Period p → ℝ) (t : Period p) :
    WholeReference.before a x t = if t.val+1 = 1 then a else
      ∑ i : Period p, if i.val+1+1=t.val+1 then x i else 0 := prior a x id t

theorem orderA (h k t : ℕ) :
    (h+1+k > t+1 ∧ h+1 ≤ t+1) ↔ (h ≤ t ∧ t < h+k) := by omega
theorem orderB (h k t : ℕ) :
    (h+1+k ≥ t+1 ∧ h+1 < t+1) ↔ (h < t ∧ t ≤ h+k) := by omega

theorem generation (d : GInput p) (x : Decision p) :
    (gold p).feasible d x ↔ (submitted p).feasible d (x.toPlan,x.fee) := by
  dsimp only [gold,model,feasible,submitted]
  simp only [priorP,prior _ _ WholeReference.bit]
  simp only [WholeReference.bit,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,orderA,orderB]
  constructor
  · rintro ⟨per,need⟩
    refine ⟨fun i t => (per i t).2.2.2.2.2.2.2.2.2,fun i t => (per i t).2.1,
      fun i t => (per i t).2.2.1,fun i t => (per i t).2.2.2.1,
      fun i t => (per i t).2.2.2.2.1,fun i t => (per i t).2.2.2.2.2.1,?_,
      fun t => (need t).1,fun t => (need t).2,?_⟩
    · intro i t
      obtain ⟨a,b,c,_⟩ := (per i t).2.2.2.2.2.2
      exact ⟨a,b,c⟩
    · rintro i t k ⟨lo,hi⟩
      exact (per i t).1 k.val lo (by omega)
  · rintro ⟨nn,eq,up,down,rise,fall,cap,load,reserve,fee⟩
    refine ⟨fun i t => ⟨?_,eq i t,up i t,down i t,rise i t,fall i t,(cap i t).1,(cap i t).2.1,(cap i t).2.2,nn i t⟩,
      fun t => ⟨load t,reserve t⟩⟩
    intro k lo hi
    exact fee i t ⟨k,lt_of_le_of_lt hi t.isLt⟩ ⟨lo,Nat.lt_succ_of_le hi⟩

theorem costs (d : GInput p) (x : Decision p) :
    (gold p).value d x = (submitted p).value d (x.toPlan,x.fee) := by
  simp only [gold,model,submitted,WholeReference.bit,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨_,(generation d x).mp h,rfl,(costs d x).symm⟩
  · rintro d _ ⟨x,q⟩ h
    exact ⟨_,(generation d ⟨x,q⟩).mpr h,rfl,costs d ⟨x,q⟩⟩
end
#print axioms generation
#print axioms costs
#print axioms fullClaim

#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check generation
#check costs
#check fullClaim
