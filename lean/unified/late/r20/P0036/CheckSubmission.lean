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

namespace Retention
open WholeReference
open scoped BigOperators
theorem complement {n : Nat} (f : Fin n → ℝ) (penalty : ℝ) (risk : ℝ) :
    ((∑ j, (1 - f j)) + penalty ≤ (n:ℝ)*risk) ↔
    ((n:ℝ) - (n:ℝ)*risk + penalty ≤ ∑ j, f j) := by
  rw [Finset.sum_sub_distrib]
  have h : (∑ _ : Fin n, (1 : ℝ)) = n := by simp
  rw [h]
  constructor <;> intro h' <;> linarith
theorem total {p : Parameter} (d : Input p) (x : Plan p) (h : (gold p).feasible d x) :
    ∀ i, (∑ l, d.resource i l * x.purchase l) ≤ 1 * d.capacity i := by
  intro i
  have c := h.2.2.2 (0 : J p)
  have hs := c.2.2.1 i
  have ho := c.2.2.2.1 i
  have he := c.2.2.2.2.1
  let z : ℝ := if x.keep 0 then 1 else 0
  change (∑ l, d.resource i l * x.selectedPart 0 l) ≤ d.capacity i*z at hs
  change (∑ l, d.resource i l * x.otherPart 0 l) ≤ d.capacity i*(1-z) at ho
  simp only [he, mul_add, Finset.sum_add_distrib]
  linarith

theorem lhsOne {p : Parameter} (d : Input p) (x : V p) (i : I p) :
    lhs d i x 1 = d.response i x := by funext c; simp [lhs]
theorem rhsOne {p : Parameter} (d : Input p) (x : V p) (i : I p) :
    rhs d i x 1 = d.limit i x := by simp [rhs]
theorem lhsBit {p : Parameter} (d : Input p) (x : V p) (i : I p) (b : Bool) :
    lhs d i x (WholeReference.bit b) = if b then d.response i x else d.responseAtZero i x := by
  cases b
  · simp [WholeReference.bit,lhs]
  · simp [WholeReference.bit,lhsOne]
theorem rhsBit {p : Parameter} (d : Input p) (x : V p) (i : I p) (b : Bool) :
    rhs d i x (WholeReference.bit b) = if b then d.limit i x else d.limitAtZero i x := by
  cases b
  · simp [WholeReference.bit,rhs]
  · simp [WholeReference.bit,rhsOne]
theorem both (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · intro h
    have agg := total d x h
    simp only [one_mul] at agg
    simp only [model, keepsEnough, complement, riskRow, lhsOne, lhsBit, rhsBit, dot, inPoly] at h
    obtain ⟨count,positive,risk,r⟩ := h
    refine ⟨positive,?_,agg,?_,?_,risk,?_,count⟩
    · intro j
      have q := (r j).2.2.2.2.2
      exact ⟨q.1,q.2.1⟩
    · exact fun j a => ((r j).2.2.2.2.1 a).symm
    · intro j
      obtain ⟨a,b,c,e,_,_,_,u,_⟩ := r j
      refine ⟨?_,a,b,u⟩
      intro t
      exact ⟨(c t).trans_eq (mul_comm _ _), (e t).trans_eq (mul_comm _ _)⟩
    · exact fun i j => (r j).2.2.2.2.2.2.2.2 i
  · rintro ⟨positive,margin,_,split,row,risk,resp,count⟩
    simp only [model, keepsEnough, complement, riskRow, lhsOne, lhsBit, rhsBit, dot, inPoly]
    refine ⟨count,positive,risk,?_⟩
    intro j
    obtain ⟨q,a,b,c⟩ := row j
    exact ⟨a,b,fun r => (q r).1.trans_eq (mul_comm _ _),fun r => (q r).2.trans_eq (mul_comm _ _),
      fun i => (split j i).symm,(margin j).1,(margin j).2,c,fun i => resp i j⟩
end Retention

theorem wholeVerified : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(Retention.both p d x).mp h,rfl,rfl⟩
  · intro d _ x h
    exact ⟨x,(Retention.both p d x).mpr h,rfl,Eq.symm (rfl)⟩
#print axioms wholeVerified
