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
private theorem order151 (a b M : ℝ) :
    (let z : ℝ := if a < b then 1 else 0
     a + 1 - M*(1-z) ≤ b ∧ b + 1 - M*z ≤ a) ↔
    (a-b-1 ≥ 0 ∧ b-a-1 ≥ -M ∨ b-a-1 ≥ 0 ∧ a-b-1 ≥ -M) := by
  dsimp only
  split <;> constructor
  · intro h; right; constructor <;> linarith
  · rintro (h|h) <;> constructor <;> linarith
  · intro h; left; constructor <;> linarith
  · rintro (h|h) <;> constructor <;> linarith

private theorem bound151 {M g : ℝ} (a : |g| ≤ M) :
    -M * (if decide (g ≤ 0) = true then 1 else 0) ≤ g ∧
    g ≤ M * (1 - (if decide (g ≤ 0) = true then 1 else 0)) := by
  obtain ⟨a,b⟩ := abs_le.mp a
  simp only [decide_eq_true_eq]
  split <;> constructor <;> linarith

theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    change Plan p at x
    change feasible d x at hx
    obtain ⟨⟨t,s,r,a⟩,⟨f,g,h⟩,u,v,w⟩ := hx
    refine ⟨x,⟨?_,s,r,?_,?_,a,?_,v,w⟩,rfl,rfl⟩
    · exact fun i j => ⟨⟨(t i j).1,(t i j).2.2⟩,(t i j).2.1⟩
    · rintro i j ⟨e,n⟩
      exact (order151 (depart x i) (depart x j) d.bigM).mp (f i j n e)
    · intro i
      refine ⟨fun j => decide (readyGap d x i j ≤ 0),fun j e => bound151 (g i j e),?_⟩
      simp only [decide_eq_true_eq]
      exact h i
    · rintro i j ⟨e,b⟩
      exact u j i e b
  · intro d hd x hx
    change Plan p at x
    obtain ⟨t,s,r,f,g,a,u,v,w⟩ := hx
    refine ⟨x,?_,rfl,rfl⟩
    change feasible d x
    refine ⟨⟨fun i j => ⟨(t i j).1.1,(t i j).2,(t i j).1.2⟩,s,r,a⟩,⟨?_,?_,?_⟩,fun i j e b => u j i ⟨e,b⟩,v,w⟩
    · intro i j n e
      exact (order151 (depart x i) (depart x j) d.bigM).mpr (f i j ⟨e,n⟩)
    · intro i j e
      obtain ⟨y,hy,_⟩ := g i
      have h := hy j e
      unfold readyGap trainSize depart
      apply abs_le.mpr
      have hm := hd.2.1
      cases q : y j <;> rw [q] at h <;> norm_num at h <;> constructor <;> linarith
    · intro i
      obtain ⟨y,hy,h⟩ := g i
      apply le_trans h
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro j _
      split
      · next h1 =>
        have he := hy j h1.1.symm
        rw [h1.2] at he
        norm_num at he
        rw [if_pos (show d.endDepot j = d.startDepot i ∧ readyGap d x i j ≤ 0 from ⟨h1.1,sub_nonpos.mpr he.2⟩)]
        exact le_rfl
      · split
        · unfold trainSize; exact Nat.cast_nonneg _
        · exact le_rfl
end
#print axioms effective

theorem reviewedBoth (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := effective p
#print axioms reviewedBoth

#check reviewedBoth

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := reviewedBoth
#print axioms R13exact
#check R13exact
#check effective
#check reviewedBoth
